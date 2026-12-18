import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

private def NonzeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState), m s = .err code s' → code ≠ 0

private theorem NonzeroErr.pure {α : Type} (a : α) : NonzeroErr (Pure.pure a : SolanaM α) := by
  intro s code s' h; cases h

private theorem NonzeroErr.solanaPure {α : Type} (a : α) : NonzeroErr (SolanaM.pure a) := by
  intro s code s' h; cases h

private theorem NonzeroErr.fail {α : Type} {code : UInt64} (h : code ≠ 0) :
    NonzeroErr (SolanaM.fail code : SolanaM α) := by
  intro s c s' hc; cases hc; exact h

private theorem NonzeroErr.require {cond : Bool} {code : UInt64} (h : code ≠ 0) :
    NonzeroErr (SolanaM.require cond code) := by
  intro s c s' hc
  unfold SolanaM.require at hc
  cases cond <;> simp [SolanaM.pure, SolanaM.fail] at hc
  · obtain ⟨rfl, -⟩ := hc; exact h

private theorem NonzeroErr.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NonzeroErr m) (hf : ∀ a, NonzeroErr (f a)) : NonzeroErr (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    obtain ⟨rfl, -⟩ := SvmStep.err.inj h
    exact hm s c st hm_eq
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 code s' h

private theorem NonzeroErr.ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : NonzeroErr m) (hn : NonzeroErr n) : NonzeroErr (if c then m else n) := by
  intro s code s' h
  split at h
  · exact hm s code s' h
  · exact hn s code s' h

private theorem NonzeroErr.rawLoadU8 (p : Ptr) : NonzeroErr (rawLoadU8 p) := by
  intro s code s' h; cases h

private theorem NonzeroErr.rawLoadU64 (p : Ptr) : NonzeroErr (rawLoadU64 p) := by
  intro s code s' h; cases h

private theorem NonzeroErr.rawStoreU64 (p : Ptr) (v : UInt64) : NonzeroErr (rawStoreU64 p v) := by
  intro s code s' h; cases h

private theorem NonzeroErr.loadU64 (p : Ptr) (off : UInt64) : NonzeroErr (loadU64 p off) :=
  NonzeroErr.rawLoadU64 _

private theorem NonzeroErr.nextCursor (acc : AccountView) : NonzeroErr (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact NonzeroErr.bind (NonzeroErr.rawLoadU8 _) fun _ =>
    NonzeroErr.ite (NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ => NonzeroErr.pure _)
      (NonzeroErr.pure _)

private theorem NonzeroErr.skipAccounts (cursor : Ptr) (rem : UInt64) :
    NonzeroErr (Input.skipAccounts cursor rem) := by
  intro s code s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr) (st : SvmState), r.toNat = n →
      Input.skipAccounts c r st = .err code s' → code ≠ 0 from
    this rem.toNat rem cursor s rfl h
  intro n
  induction n with
  | zero =>
    intro r c st hr h
    have hr0 : r = 0 := by
      apply UInt64.toNat_inj.mp
      rw [hr]; rfl
    simp [Input.skipAccounts, hr0] at h
    cases h
  | succ n ih =>
    intro r c st hr h
    have hr0 : r ≠ 0 := by
      intro hz; rw [hz] at hr; simp at hr
    rw [Input.skipAccounts] at h
    simp only [hr0, ↓reduceDIte] at h
    -- bind nextCursor
    change SolanaM.bind (AccountView.nextCursor c) (fun next => Input.skipAccounts next (r - 1)) st = .err code s' at h
    unfold SolanaM.bind at h
    cases hnc : AccountView.nextCursor c st with
    | err cd st' =>
      rw [hnc] at h
      obtain ⟨rfl, -⟩ := SvmStep.err.inj h
      exact NonzeroErr.nextCursor c st cd st' hnc
    | ok nxt s1 =>
      rw [hnc] at h
      have hlt : (r - 1).toNat = n := by
        have hpos : 0 < r.toNat := by omega
        have hsub := UInt64.toNat_sub_of_le (a := r) (b := 1) (by
          apply UInt64.le_iff_toNat_le.mpr
          simp; omega)
        simp at hsub
        omega
      dsimp only at h
      exact ih (r - 1) nxt s1 hlt h

private theorem NonzeroErr.parse2 (input : Ptr) : NonzeroErr (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  exact NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.require (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.nextCursor _) fun _ =>
    NonzeroErr.bind (NonzeroErr.nextCursor _) fun _ =>
    NonzeroErr.bind (NonzeroErr.skipAccounts _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.pure _

private theorem NonzeroErr.requireNonDup (acc : AccountView) (err : UInt64) (h : err ≠ 0) :
    NonzeroErr (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact NonzeroErr.bind (NonzeroErr.rawLoadU8 _) fun _ => NonzeroErr.require h

private theorem NonzeroErr.isSigner (acc : AccountView) : NonzeroErr (AccountView.isSigner acc) := by
  unfold AccountView.isSigner
  exact NonzeroErr.bind (NonzeroErr.rawLoadU8 _) fun _ => NonzeroErr.pure _

private theorem NonzeroErr.isWritable (acc : AccountView) : NonzeroErr (AccountView.isWritable acc) := by
  unfold AccountView.isWritable
  exact NonzeroErr.bind (NonzeroErr.rawLoadU8 _) fun _ => NonzeroErr.pure _

private theorem NonzeroErr.requireSigner (acc : AccountView) (err : UInt64) (h : err ≠ 0) :
    NonzeroErr (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner
  exact NonzeroErr.bind (NonzeroErr.isSigner acc) fun _ => NonzeroErr.require h

private theorem NonzeroErr.requireWritable (acc : AccountView) (err : UInt64) (h : err ≠ 0) :
    NonzeroErr (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable
  exact NonzeroErr.bind (NonzeroErr.isWritable acc) fun _ => NonzeroErr.require h

private theorem NonzeroErr.pubkeyEq (p1 p2 : Ptr) : NonzeroErr (pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.ite (NonzeroErr.pure _) ?_
  refine NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.ite (NonzeroErr.pure _) ?_
  refine NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.ite (NonzeroErr.pure _) ?_
  exact NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.pure _

private theorem NonzeroErr.requireKeyEq (p1 p2 : Ptr) (err : UInt64) (h : err ≠ 0) :
    NonzeroErr (requireKeyEq p1 p2 err) := by
  unfold LeanSVM.requireKeyEq
  exact NonzeroErr.bind (NonzeroErr.pubkeyEq p1 p2) fun _ => NonzeroErr.require h

private theorem NonzeroErr.pubkeyCopy (dst src : Ptr) : NonzeroErr (pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  exact NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawStoreU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawStoreU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawStoreU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.rawStoreU64 _ _

private theorem NonzeroErr.dataLen (acc : AccountView) : NonzeroErr (AccountView.dataLen acc) := by
  unfold AccountView.dataLen
  exact NonzeroErr.rawLoadU64 _

private theorem NonzeroErr.readDataU64 (acc : AccountView) (off : UInt64) :
    NonzeroErr (AccountView.readDataU64 acc off) := by
  unfold AccountView.readDataU64
  exact NonzeroErr.rawLoadU64 _

private theorem NonzeroErr.writeDataU64 (acc : AccountView) (off v : UInt64) :
    NonzeroErr (AccountView.writeDataU64 acc off v) := by
  unfold AccountView.writeDataU64
  exact NonzeroErr.rawStoreU64 _ _

private theorem NonzeroErr.reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NonzeroErr (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  exact NonzeroErr.ite (NonzeroErr.fail (by decide)) <|
    NonzeroErr.ite (NonzeroErr.fail (by decide)) <|
    NonzeroErr.ite (NonzeroErr.fail (by decide)) <|
    NonzeroErr.ite (NonzeroErr.fail (by decide)) (NonzeroErr.solanaPure _)

private theorem NonzeroErr.initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NonzeroErr (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  exact NonzeroErr.bind (NonzeroErr.requireSigner _ _ (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.readDataU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.require (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.require (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.pubkeyCopy _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.writeDataU64 _ _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.writeDataU64 _ _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.writeDataU64 _ _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.writeDataU64 _ _ _) fun _ =>
    NonzeroErr.writeDataU64 _ _ _

private theorem NonzeroErr.reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NonzeroErr (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  exact NonzeroErr.bind (NonzeroErr.readDataU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.require (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.requireKeyEq _ _ _ (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.readDataU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.readDataU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.readDataU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.readDataU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.reserve _ _ _ _ _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.writeDataU64 _ _ _) fun _ =>
    NonzeroErr.writeDataU64 _ _ _

private theorem NonzeroErr.entrypoint (input : Ptr) : NonzeroErr (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts
  refine NonzeroErr.bind (NonzeroErr.rawLoadU64 _) fun _ =>
    NonzeroErr.bind (NonzeroErr.require (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.parse2 _) fun parsed =>
    NonzeroErr.bind (NonzeroErr.require (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.requireNonDup _ _ (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.requireNonDup _ _ (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.requireWritable _ _ (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.requireSigner _ _ (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.requireKeyEq _ _ _ (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.dataLen _) fun _ =>
    NonzeroErr.bind (NonzeroErr.require (by decide)) fun _ =>
    NonzeroErr.bind (NonzeroErr.loadU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.loadU64 _ _) fun _ =>
    NonzeroErr.bind (NonzeroErr.loadU64 _ _) fun _ => ?_
  exact NonzeroErr.ite (NonzeroErr.initializeQuota _ _ _ _) <|
    NonzeroErr.ite (NonzeroErr.reserveQuota _ _ _ _) (NonzeroErr.fail (by decide))


open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have ok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      obtain ⟨-, rfl⟩ := accepted
      cases u
      rfl
    | err code st' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      obtain ⟨rfl, -⟩ := accepted
      exact absurd rfl (NonzeroErr.entrypoint input state 0 result h)
  unfold Foundra.SpendQuota.entrypoint at ok
  simp only [bind_ok_iff] at ok
  rcases ok with ⟨count, s1, hcount, ok⟩
  rcases ok with ⟨u1, s2, hreq1, ok⟩
  rcases ok with ⟨parsed, s3, hparse, ok⟩
  obtain ⟨quota, auth, ix, programId⟩ := parsed
  rcases ok with ⟨u2, s4, hlen, ok⟩
  rcases ok with ⟨u3, s5, hndq, ok⟩
  rcases ok with ⟨u4, s6, hnda, ok⟩
  rcases ok with ⟨u5, s7, hwrit, ok⟩
  rcases ok with ⟨u6, s8, hsign, ok⟩
  rcases ok with ⟨u7, s9, howner, ok⟩
  rcases ok with ⟨size, s10, hsize, ok⟩
  rcases ok with ⟨u8, s11, hreqsize, ok⟩
  rcases ok with ⟨operation, s12, hop, ok⟩
  rcases ok with ⟨first, s13, hfirst, ok⟩
  rcases ok with ⟨secondv, s14, hsecondv, ok⟩
  simp only [Input.numAccounts, rawLoadU64_ok_iff] at hcount
  obtain ⟨rfl, rfl⟩ := hcount
  rw [require_ok_iff] at hreq1
  obtain ⟨hcount2, rfl⟩ := hreq1
  unfold Input.parse2 at hparse
  simp only [bind_ok_iff] at hparse
  rcases hparse with ⟨n, t1, hn, hparse⟩
  rcases hparse with ⟨u, t2, hnreq, hparse⟩
  rcases hparse with ⟨acc1, t3, hacc1, hparse⟩
  rcases hparse with ⟨after1, t4, hafter1, hparse⟩
  rcases hparse with ⟨after, t5, hskip, hparse⟩
  rcases hparse with ⟨ixLen, t6, hixlen, hparse⟩
  simp only [Input.numAccounts, rawLoadU64_ok_iff] at hn
  obtain ⟨rfl, rfl⟩ := hn
  rw [require_ok_iff] at hnreq
  obtain ⟨-, rfl⟩ := hnreq
  rw [second] at hacc1
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hacc1
  have h2 : t2.readU64 input = 2 := by simpa using hcount2
  have ht4 : t4 = t2 := by
    unfold AccountView.nextCursor at hafter1
    simp only [bind_ok_iff, rawLoadU8_ok_iff] at hafter1
    rcases hafter1 with ⟨dup, st, ⟨rfl, rfl⟩, hafter1⟩
    split at hafter1
    · rcases hafter1 with ⟨dlen, st, ⟨rfl, rfl⟩, -, rfl⟩
      rfl
    · obtain ⟨-, rfl⟩ := hafter1
      rfl
  subst ht4
  rw [h2] at hskip
  simp [Input.skipAccounts] at hskip
  obtain ⟨rfl, rfl⟩ := hskip
  simp only [rawLoadU64_ok_iff] at hixlen
  obtain ⟨rfl, rfl⟩ := hixlen
  simp only [pure_ok_iff, Prod.mk.injEq] at hparse
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hparse
  rw [require_ok_iff] at hlen
  obtain ⟨-, rfl⟩ := hlen
  have hndq' := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hndq
  obtain ⟨-, rfl⟩ := hndq'
  have hnda' := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hnda
  obtain ⟨-, rfl⟩ := hnda'
  dsimp only at hwrit hsign howner hsize hop hfirst hsecondv ok
  obtain ⟨-, rfl⟩ := (requireWritable_ok_iff _ _ _ _).mp hwrit
  obtain ⟨hsigner, rfl⟩ := (requireSigner_ok_iff _ _ _ _).mp hsign
  obtain ⟨-, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp howner
  simp only [AccountView.dataLen, rawLoadU64_ok_iff] at hsize
  obtain ⟨rfl, rfl⟩ := hsize
  rw [require_ok_iff] at hreqsize
  obtain ⟨-, rfl⟩ := hreqsize
  simp only [loadU64_ok_iff] at hop hfirst hsecondv
  obtain ⟨rfl, rfl⟩ := hop
  obtain ⟨rfl, rfl⟩ := hfirst
  obtain ⟨rfl, rfl⟩ := hsecondv
  by_cases h1 : (s14.readU64 (after + 8) == 1) = true
  · have h1' : s14.readU64 (after + 8) = 1 := by simpa using h1
    simp [h1'] at ok
    have hrej := Foundra.SpendQuota.initializeQuotaRejectsInitialized (Input.firstAccount input) auth
      (s14.readU64 (after + 8 + 8)) (s14.readU64 (after + 8 + 16)) s14 (by rw [initialized]; decide)
    simp [SolanaM.runEntry, ok] at hrej
  by_cases h2op : (s14.readU64 (after + 8) == 2) = true
  · have h1' : s14.readU64 (after + 8) ≠ 1 := by simpa using h1
    have h2' : s14.readU64 (after + 8) = 2 := by simpa using h2op
    simp [h2'] at ok
    unfold Foundra.SpendQuota.reserveQuota at ok
    simp only [bind_ok_iff] at ok
    rcases ok with ⟨version, st, hver, ok⟩
    rcases ok with ⟨u9, st, hreq, ok⟩
    rcases ok with ⟨u10, st, hkey, ok⟩
    simp only [AccountView.readDataU64, rawLoadU64_ok_iff] at hver
    obtain ⟨rfl, rfl⟩ := hver
    rw [require_ok_iff] at hreq
    obtain ⟨-, rfl⟩ := hreq
    obtain ⟨hkeyEq, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hkey
    exact ⟨hsigner, hkeyEq⟩
  · have h1' : s14.readU64 (after + 8) ≠ 1 := by simpa using h1
    have h2' : s14.readU64 (after + 8) ≠ 2 := by simpa using h2op
    simp [h1', h2', SolanaM.fail] at ok
