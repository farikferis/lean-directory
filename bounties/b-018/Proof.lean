import LeanMultisig.Model.Proofs

open LeanMultisig.Model

/-- Invariant carried through a run of approve/reject votes. -/
private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem approve_approved_mem {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalApprove ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact (LeanMultisig.Model.Proofs.mem_insertKeySorted member k q.approved).mp hk
  | _ => rw [hst] at h; cases h

private theorem reject_approved_mem {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalReject ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k ∈ q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk
  | _ => rw [hst] at h; cases h

private theorem reject_status_ne_approved {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalReject ms q member now = .ok q') (ts : Int) :
    q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts' =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      dsimp only
      split <;> intro hc <;> cases hc
  | _ => rw [hst] at h; cases h

private theorem step_inv {ms : Multisig} {q q' : Proposal}
    (hinv : VoteInv ms q) {b : Bool} {k : Pubkey} {t : Int}
    (h : (if b then proposalApprove ms q k t else proposalReject ms q k t) = .ok q') :
    VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hinv
  cases b with
  | true =>
      simp only [↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ :=
        LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' k t hndA hndR hdisj h
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · intro x hx
        rcases approve_approved_mem h x hx with rfl | hx'
        · exact (LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' x t h).2
        · exact hvote x hx'
      · intro ts happ
        exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q q' k t ts h happ
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ :=
        LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' k t hndA hndR hdisj h
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · intro x hx
        exact hvote x (reject_approved_mem h x hx)
      · intro ts happ
        exact absurd happ (reject_status_ne_approved h ts)

private theorem run_inv (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      VoteInv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      VoteInv ms p := by
  intro votes
  induction votes with
  | nil =>
      intro q p hinv hrun
      simp only [List.foldlM_nil] at hrun
      change Except.ok q = Except.ok p at hrun
      injection hrun with hrun
      subst hrun
      exact hinv
  | cons v vs ih =>
      intro q p hinv hrun
      obtain ⟨b, k, t⟩ := v
      rw [List.foldlM_cons] at hrun
      dsimp only at hrun
      cases hs : (if b then proposalApprove ms q k t else proposalReject ms q k t) with
      | error e =>
          rw [hs] at hrun
          cases hrun
      | ok q' =>
          rw [hs] at hrun
          exact ih q' p (step_inv hinv hs) hrun

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hp0 : p0.approved = [] ∧ p0.rejected = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  have hinv0 : VoteInv ms p0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hp0.1]; exact List.nodup_nil
    · rw [hp0.2.1]; exact List.nodup_nil
    · intro k hk; rw [hp0.1] at hk; cases hk
    · intro k hk; rw [hp0.1] at hk; cases hk
    · intro ts' hst; rw [hp0.2.2] at hst; cases hst
  obtain ⟨hnd, -, -, hvote, hthr⟩ := run_inv ms votes p0 p hinv0 hrun
  exact ⟨hnd, hvote, hthr ts happ⟩
