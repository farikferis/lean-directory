import Geppetto

open LeanSVM

private theorem read_disj {s : SvmState} {a b v : UInt64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU64 a v).readU64 b = s.readU64 b :=
  LeanSVM.Verify.readU64_writeU64_disjoint_span s a b v ha hb h

private theorem mem_out {s : SvmState} {a x v : UInt64}
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  LeanSVM.Verify.mem_writeU64_outside_span s a x v ha (by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold LeanSVM.Verify.inSpan
    omega)

private theorem mem_zero {s : SvmState} {a x : UInt64}
    (ha : a.toNat + 8 < 2 ^ 64)
    (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + 8) :
    (s.writeU64 a 0).mem x = 0 :=
  LeanSVM.CPI.mem_writeU64_zero_inside s a x ha h1 h2

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hspec.2.2.2] at h
            dsimp only [LeanSVM.AccountView.setLamports, LeanSVM.AccountView.dataLen,
              LeanSVM.rawLoadU64, LeanSVM.rawStoreU64, SolanaM.bind] at h
            -- Address arithmetic in Nat (no wrap for target, recipient word bounded).
            have htNat : target.toNat + 256 ≤ 2 ^ 64 := by
              have h1 := UInt64.le_iff_toNat_le.mp htgt
              have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
              omega
            have hrNat : (recipient + ABI.accLamportsOffset).toNat + 9 ≤ 2 ^ 64 := by
              have h1 := UInt64.le_iff_toNat_le.mp hrec
              have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
              omega
            have haddr : ∀ c : UInt64, c.toNat ≤ 96 →
                (target + c).toNat = target.toNat + c.toNat :=
              fun c hc => LeanSVM.Verify.u64_add_toNat_noWrap (by omega)
            have h40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
              rw [haddr _ (by decide)]; rfl
            have h72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
              rw [haddr _ (by decide)]; rfl
            have h80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
              rw [haddr _ (by decide)]; rfl
            have h88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
              rw [haddr _ (by decide)]; rfl
            have hown : ∀ c : UInt64, c.toNat ≤ 56 →
                (target + ABI.accOwnerOffset + c).toNat = target.toNat + 40 + c.toNat := by
              intro c hc
              rw [LeanSVM.Verify.u64_add_toNat_noWrap (by rw [h40]; omega), h40]
            have hown8 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
              rw [hown 8 (by decide)]; rfl
            have hown16 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
              rw [hown 16 (by decide)]; rfl
            have hown24 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
              rw [hown 24 (by decide)]; rfl
            have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤
                  target.toNat + 40 ∨
                target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
              rcases hdisj with hd | hd
              · left
                have h1 := UInt64.le_iff_toNat_le.mp hd
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (by have h8 : (8 : UInt64).toNat = 8 := rfl; omega), h40] at h1
                have h8 : (8 : UInt64).toNat = 8 := rfl
                rw [h8] at h1; omega
              · right
                have h1 := UInt64.le_iff_toNat_le.mp hd
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (by have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h88]; omega), h88] at h1
                have h8 : (8 : UInt64).toNat = 8 := rfl
                rw [h8] at h1; omega
            obtain ⟨s2, hs2def⟩ : ∃ x : SvmState, x =
                (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                  (recipient + ABI.accLamportsOffset) newRec := ⟨_, rfl⟩
            rw [← hs2def] at h
            have hs2_tgt : s2.readU64 (target + ABI.accLamportsOffset) = 0 := by
              rw [hs2def, read_disj (by omega) (by rw [h72]; omega)
                (by rw [h72]; omega), SvmState.readU64_writeU64_same]
            have hs2_rec : s2.readU64 (recipient + ABI.accLamportsOffset) = newRec := by
              rw [hs2def, SvmState.readU64_writeU64_same]
            -- Common finish: from any intermediate state with the two lamport
            -- reads settled, the remaining five zero writes give the goal.
            have finish : ∀ s3 : SvmState,
                s3.readU64 (target + ABI.accLamportsOffset) = 0 →
                s3.readU64 (recipient + ABI.accLamportsOffset) = newRec →
                s' = (((((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
                    (target + ABI.accOwnerOffset) 0).writeU64
                    (target + ABI.accOwnerOffset + 8) 0).writeU64
                    (target + ABI.accOwnerOffset + 16) 0).writeU64
                    (target + ABI.accOwnerOffset + 24) 0) →
                s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
                s'.readU64 (recipient + ABI.accLamportsOffset) =
                  s.readU64 (recipient + ABI.accLamportsOffset) +
                    s.readU64 (target + ABI.accLamportsOffset) ∧
                s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
                ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
              intro s3 h3t h3r hs'
              rw [hs']
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [read_disj (by rw [hown24]; omega) (by rw [h72]; omega)
                    (by rw [hown24, h72]; omega),
                  read_disj (by rw [hown16]; omega) (by rw [h72]; omega)
                    (by rw [hown16, h72]; omega),
                  read_disj (by rw [hown8]; omega) (by rw [h72]; omega)
                    (by rw [hown8, h72]; omega),
                  read_disj (by rw [h40]; omega) (by rw [h72]; omega)
                    (by rw [h40, h72]; omega),
                  read_disj (by rw [h80]; omega) (by rw [h72]; omega)
                    (by rw [h80, h72]; omega)]
                exact h3t
              · rw [read_disj (by rw [hown24]; omega) (by omega)
                    (by rw [hown24]; omega),
                  read_disj (by rw [hown16]; omega) (by omega)
                    (by rw [hown16]; omega),
                  read_disj (by rw [hown8]; omega) (by omega)
                    (by rw [hown8]; omega),
                  read_disj (by rw [h40]; omega) (by omega) (by rw [h40]; omega),
                  read_disj (by rw [h80]; omega) (by omega) (by rw [h80]; omega)]
                rw [h3r, hspec.2.1]
              · rw [read_disj (by rw [hown24]; omega) (by rw [h80]; omega)
                    (by rw [hown24, h80]; omega),
                  read_disj (by rw [hown16]; omega) (by rw [h80]; omega)
                    (by rw [hown16, h80]; omega),
                  read_disj (by rw [hown8]; omega) (by rw [h80]; omega)
                    (by rw [hown8, h80]; omega),
                  read_disj (by rw [h40]; omega) (by rw [h80]; omega)
                    (by rw [h40, h80]; omega),
                  SvmState.readU64_writeU64_same]
              · intro k hk
                have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hx : (target + ABI.accOwnerOffset + k).toNat =
                    target.toNat + 40 + k.toNat := hown k (by omega)
                by_cases h8 : k.toNat < 8
                · rw [mem_out (by rw [hown24]; omega)
                      (by rw [hown24, hx]; omega),
                    mem_out (by rw [hown16]; omega)
                      (by rw [hown16, hx]; omega),
                    mem_out (by rw [hown8]; omega)
                      (by rw [hown8, hx]; omega),
                    mem_zero (by rw [h40]; omega) (by rw [h40, hx]; omega)
                      (by rw [h40, hx]; omega)]
                · by_cases h16 : k.toNat < 16
                  · rw [mem_out (by rw [hown24]; omega)
                        (by rw [hown24, hx]; omega),
                      mem_out (by rw [hown16]; omega)
                        (by rw [hown16, hx]; omega),
                      mem_zero (by rw [hown8]; omega)
                        (by rw [hown8, hx]; omega)
                        (by rw [hown8, hx]; omega)]
                  · by_cases h24 : k.toNat < 24
                    · rw [mem_out (by rw [hown24]; omega)
                          (by rw [hown24, hx]; omega),
                        mem_zero (by rw [hown16]; omega)
                          (by rw [hown16, hx]; omega)
                          (by rw [hown16, hx]; omega)]
                    · rw [mem_zero (by rw [hown24]; omega)
                          (by rw [hown24, hx]; omega)
                          (by rw [hown24, hx]; omega)]
            by_cases hd : 8 ≤ s2.readU64 (target + ABI.accDataLenOffset)
            · simp [hd, SolanaM.bind, LeanSVM.rawStoreU64,
                LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr] at h
              cases h
              apply finish (s2.writeU64 (target + ABI.accDataOffset) 0)
              · rw [read_disj (by rw [h88]; omega) (by rw [h72]; omega)
                  (by rw [h88, h72]; omega)]
                exact hs2_tgt
              · rw [read_disj (by rw [h88]; omega) (by omega) (by rw [h88]; omega)]
                exact hs2_rec
              · rfl
            · simp [hd, SolanaM.bind, LeanSVM.rawStoreU64,
                LeanSVM.AccountView.ownerPtr] at h
              cases h
              exact finish s2 hs2_tgt hs2_rec rfl
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
