import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

/-- One successful use either keeps `lastReset` fixed and subtracts the used amount from the
    remaining allowance, or a period reset fired and `lastReset` strictly increased. -/
theorem spendingLimitUse_step (s s' : SpendingLimit) (a n : Nat)
    (h : spendingLimitUse s a n = .ok s') :
    (s'.lastReset = s.lastReset ∧ s'.remainingAmount = s.remainingAmount - a ∧ a ≤ s.remainingAmount)
    ∨ s.lastReset < s'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (s.periodSeconds > 0 && n > s.lastReset && n - s.lastReset > s.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      simp only
      right
      have hc : s.periodSeconds > 0 ∧ n > s.lastReset ∧ n - s.lastReset > s.periodSeconds := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
      have hdiv : 0 < (n - s.lastReset) / s.periodSeconds :=
        Nat.div_pos (Nat.le_of_lt hc.2.2) hc.1
      have hprod : 0 < ((n - s.lastReset) / s.periodSeconds) * s.periodSeconds :=
        Nat.mul_pos hdiv hc.1
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      simp only
      left
      simp
      omega

/-- Folding a list of uses either ends with `lastReset` unchanged, the remaining allowance
    decreased by exactly the sum of the used amounts (each of them bounded by the allowance
    at its turn), or a period reset fired at some point and `lastReset` strictly increased. -/
theorem spendingLimitUse_foldlM (st sx : SpendingLimit) (xs : List (Nat × Nat))
    (h : xs.foldlM (fun s u => spendingLimitUse s u.1 u.2) st = .ok sx) :
    (sx.lastReset = st.lastReset ∧
        sx.remainingAmount = st.remainingAmount - (xs.map Prod.fst).sum ∧
        (xs.map Prod.fst).sum ≤ st.remainingAmount)
    ∨ st.lastReset < sx.lastReset := by
  induction xs generalizing st sx with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    exact .inl ⟨rfl, (Nat.sub_zero _).symm, Nat.zero_le _⟩
  | cons u xs ih =>
    simp only [List.foldlM_cons] at h
    cases hstep : spendingLimitUse st u.1 u.2 with
    | error e =>
      simp [hstep] at h
      cases h
    | ok s1 =>
      simp [hstep] at h
      rcases spendingLimitUse_step st s1 u.1 u.2 hstep with hstepL | hstepR
      · rcases ih s1 sx h with hxL | hxR
        · left
          simp only [List.map_cons, List.sum_cons]
          refine ⟨?_, ?_, ?_⟩
          · simp [hstepL.1, hxL.1]
          · rw [hxL.2.1, hstepL.2.1]
            exact Nat.sub_sub _ _ _
          · have h1 := hstepL.2.2
            have h2 := hxL.2.2
            rw [hstepL.2.1] at h2
            omega
        · right
          rw [← hstepL.1]
          exact hxR
      · rcases ih s1 sx h with hxL | hxR
        · right
          rw [hxL.1]
          exact hstepR
        · right
          omega

end LeanMultisig.Model

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  rcases LeanMultisig.Model.spendingLimitUse_foldlM sl sl' uses h with hleft | hgt
  · exact hleft.2.2
  · omega
