import A202883

/-! Minimality of the order-five recurrence for the actual two-column board counts.
The coefficient field is the rationals. An arbitrary initial segment may be discarded. -/

namespace A202883

private def term (n : Nat) : Rat := (a n : Rat)

private theorem term_step (n : Nat) :
    term (n+5) = 6 * term (n+4) + 2 * term (n+3) + 46 * term (n+2) +
      25 * term (n+1) + 36 * term n := by
  have h := recurrence n
  unfold term
  exact_mod_cast h

private def combination (p q r s t : Rat) (n : Nat) : Rat :=
  p * term n + q * term (n+1) + r * term (n+2) + s * term (n+3) + t * term (n+4)

private theorem combination_step (p q r s t : Rat) (n : Nat) :
    combination p q r s t (n+5) =
      6 * combination p q r s t (n+4) + 2 * combination p q r s t (n+3) +
      46 * combination p q r s t (n+2) + 25 * combination p q r s t (n+1) +
      36 * combination p q r s t n := by
  have h0 := term_step n
  have h1 := term_step (n+1)
  have h2 := term_step (n+2)
  have h3 := term_step (n+3)
  have h4 := term_step (n+4)
  unfold combination
  rw [show n+5+4 = n+4+5 by omega, h4, show n+5+3 = n+3+5 by omega, h3,
      show n+5+2 = n+2+5 by omega, h2, show n+5+1 = n+1+5 by omega, h1, h0]
  grind

private theorem propagate_zero (p q r s t : Rat) (N : Nat)
    (tail : ∀ n, N ≤ n → combination p q r s t n = 0) :
    ∀ n, combination p q r s t n = 0 := by
  induction N with
  | zero => exact fun n => tail n (Nat.zero_le n)
  | succ m ih =>
    apply ih
    intro n hn
    by_cases he : n = m
    · subst n
      have step := combination_step p q r s t m
      rw [tail _ (by omega), tail _ (by omega), tail _ (by omega),
          tail _ (by omega), tail _ (by omega)] at step
      grind
    · exact tail n (by omega)

private theorem first_terms :
    (term 0, term 1, term 2, term 3, term 4, term 5, term 6, term 7, term 8) =
    (1, 3, 35, 265, 1849, 13345, 96941, 701275, 5071167) := by
  have h0 : a 0 = 1 := congrArg Prod.fst initial
  have h1 : a 1 = 3 := congrArg (fun x => x.2.1) initial
  have h2 : a 2 = 35 := congrArg (fun x => x.2.2.1) initial
  have h3 : a 3 = 265 := congrArg (fun x => x.2.2.2.1) initial
  have h4 : a 4 = 1849 := congrArg (fun x => x.2.2.2.2) initial
  have h5 : a 5 = 13345 := by simpa only [Nat.reduceAdd,h0,h1,h2,h3,h4] using recurrence 0
  have h6 : a 6 = 96941 := by simpa only [Nat.reduceAdd,h1,h2,h3,h4,h5] using recurrence 1
  have h7 : a 7 = 701275 := by simpa only [Nat.reduceAdd,h2,h3,h4,h5,h6] using recurrence 2
  have h8 : a 8 = 5071167 := by simpa only [Nat.reduceAdd,h3,h4,h5,h6,h7] using recurrence 3
  simp only [term,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  rfl

/-- No nonzero rational linear relation among five consecutive board counts can hold
eventually. Together with `recurrence`, this proves that the minimum order is five. -/
theorem eventual_shift_independence (p q r s t : Rat) (N : Nat)
    (tail : ∀ n, N ≤ n → p * (a n : Rat) + q * (a (n+1) : Rat) +
      r * (a (n+2) : Rat) + s * (a (n+3) : Rat) + t * (a (n+4) : Rat) = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  have h := propagate_zero p q r s t N tail
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [combination,Nat.reduceAdd] at h0 h1 h2 h3 h4
  have hs := first_terms
  simp only [Prod.mk.injEq] at hs
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := hs
  simp only [s0,s1,s2,s3,s4,s5,s6,s7,s8] at h0 h1 h2 h3 h4
  grind

#print axioms eventual_shift_independence
end A202883
