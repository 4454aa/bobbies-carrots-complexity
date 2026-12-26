import Bobbies.Permutation

namespace Bobbies

def countAt (N m : Nat) : Nat := N/fac m - N/fac (m+1)
def far (N m : Nat) : Nat := N/fac (m+2)*m

/-- Costs of the eleven real compiled control paths are
11,21,13,6,4,13,13,16,13,9,21 (see the actual controller graph).
For m≥1 the shared part simplifies to (40m+13) E_m. -/
def countTerm (n N m : Nat) : Nat :=
  let E := countAt N m
  (40*m+13)*E +
    if m+1=n then 13*E else 16*E + 9*far N m + 21*(E-far N m)

def sumTerms (n N m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => countTerm n N m + sumTerms n N (m+1) k

def exactCost (n : Nat) : Nat :=
  if n=2 then 36 else 28+40*(n-1) + sumTerms n (fac n) 1 (n-1)

theorem cost_examples :
    exactCost 2 = 36 ∧ exactCost 3 = 578 ∧ exactCost 4 = 2634 ∧
    exactCost 5 = 13686 ∧ exactCost 6 = 82874 ∧ exactCost 15 = 150841094979566 := by native_decide

theorem fac_div_step (N m : Nat) :
    N / fac (m+1) = N / fac m / (m+1) := by
  rw [fac,Nat.div_div_eq_div_mul,Nat.mul_comm]

def harmonic (N m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => N/fac m + harmonic N (m+1) k

theorem harmonic_bound (N m k : Nat) (hm : 1 ≤ m) :
    harmonic N m k ≤ 2*(N/fac m) := by
  induction k generalizing m with
  | zero => simp [harmonic]
  | succ k ih =>
    simp only [harmonic]
    have hi := ih (m+1) (by omega)
    rw [fac_div_step] at hi
    have hd := Nat.mul_div_le (N/fac m) (m+1)
    have hh := Nat.mul_le_mul_right (N/fac m/(m+1)) (show 2 ≤ m+1 by omega)
    omega

theorem fac_upper (n : Nat) : fac n ≤ n^n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    simp only [fac,Nat.pow_succ]
    have h := Nat.mul_le_mul_left (n+1)
      (Nat.le_trans ih (Nat.pow_le_pow_left (show n ≤ n+1 by omega) n))
    simpa [Nat.mul_comm] using h

theorem n_le_fac (n : Nat) : n ≤ fac n := by
  cases n with
  | zero => simp [fac]
  | succ n =>
    simp only [fac]
    have h := Nat.mul_le_mul_left (n+1) (show 1 ≤ fac n from fac_pos n)
    simpa using h

theorem countTerm_bound (n N m : Nat) (hm : 1 ≤ m) :
    countTerm n N m ≤ 100*(N/fac (m-1)) := by
  have hm1 : m-1+1=m := by omega
  have hdiv : N/fac m = N/fac (m-1)/m := by
    calc
      N/fac m = N/fac (m-1+1) := by rw [hm1]
      _ = N/fac (m-1)/(m-1+1) := fac_div_step _ _
      _ = N/fac (m-1)/m := congrArg (fun k => N/fac (m-1)/k) hm1
  have hE : countAt N m ≤ N/fac m := Nat.sub_le _ _
  have hmE : m*countAt N m ≤ N/fac (m-1) := by
    have h := Nat.mul_le_mul_left m hE
    rw [hdiv] at h
    exact Nat.le_trans h (Nat.mul_div_le _ _)
  have hr : countAt N m ≤ N/fac (m-1) := by
    have h := Nat.mul_le_mul_right (countAt N m) hm
    exact Nat.le_trans (by simpa using h) hmE
  have hfar : far N m ≤ N/fac (m-1) := by
    have h0 : N/fac (m+2) ≤ N/fac (m+1) := by
      change N/fac ((m+1)+1) ≤ N/fac (m+1)
      rw [fac_div_step]; exact Nat.div_le_self _ _
    have h1 : N/fac (m+1) ≤ N/fac m := by rw [fac_div_step]; exact Nat.div_le_self _ _
    calc
      far N m ≤ N/fac m*m := Nat.mul_le_mul_right m (Nat.le_trans h0 h1)
      _ = N/fac (m-1)/m*m := by rw [hdiv]
      _ ≤ N/fac (m-1) := Nat.div_mul_le_self _ _
  have hminus : countAt N m - far N m ≤ N/fac (m-1) := Nat.le_trans (Nat.sub_le _ _) hr
  unfold countTerm
  simp only [Nat.add_mul,Nat.mul_assoc]
  split <;> omega

theorem sumTerms_bound (n N m k : Nat) (hm : 1 ≤ m) :
    sumTerms n N m k ≤ 100*harmonic N (m-1) k := by
  induction k generalizing m with
  | zero => simp [sumTerms,harmonic]
  | succ k ih =>
    have hi := ih (m+1) (by omega)
    rw [show m+1-1 = m by omega] at hi
    have ht := countTerm_bound n N m hm
    simp only [sumTerms,harmonic,Nat.mul_add]
    rw [show m-1+1=m by omega]
    omega

theorem exactCost_upper (n : Nat) (hn : 3 ≤ n) :
    exactCost n ≤ 350*fac n := by
  have ht := sumTerms_bound n (fac n) 1 (n-1) (by omega)
  rw [show 1-1=0 by omega] at ht
  have hh : harmonic (fac n) 0 (n-1) ≤ 3*fac n := by
    have h := harmonic_bound (fac n) 1 (n-2) (by omega)
    simp [fac] at h
    rw [show n-1=(n-2)+1 by omega]
    simp [harmonic,fac]
    omega
  have hf := n_le_fac n
  unfold exactCost
  split
  · omega
  · omega

theorem exactCost_lower (n : Nat) (hn : 3 ≤ n) :
    fac n ≤ exactCost n := by
  have hterm : fac n ≤ countTerm n (fac n) 1 := by
    have hd := Nat.mul_div_le (fac n) 2
    unfold countTerm countAt
    simp [fac]
    split <;> omega
  unfold exactCost
  rw [if_neg (by omega : n≠2),show n-1=(n-2)+1 by omega]
  simp only [sumTerms]
  omega

def area (n : Nat) : Nat := 25*max 81 (2*n+61)

theorem area_bounds (n : Nat) (hn : 3 ≤ n) : n ≤ area n ∧ area n ≤ 700*n := by
  unfold area
  simp [Nat.max_def]
  split <;> omega

/-- Explicit elementary interpretation of A^Theta(A) for the count formula. -/
theorem area_growth (n : Nat) (hn : 5600 ≤ n) :
    (area n)^(area n/5600) ≤ exactCost n ∧ exactCost n ≤ (area n)^(area n+1) := by
  obtain ⟨ha,hA⟩ := area_bounds n (by omega)
  constructor
  · have h1 : area n ≤ (n/2)^2 := by
      rw [Nat.pow_succ,Nat.pow_one]
      have hx := Nat.mul_le_mul_right (n/2) (show 2800 ≤ n/2 by omega)
      omega
    have hd := Nat.mul_div_le (area n) 5600
    have he : 2*(area n/5600) ≤ n/2 := by omega
    calc
      (area n)^(area n/5600) ≤ ((n/2)^2)^(area n/5600) := Nat.pow_le_pow_left h1 _
      _ = (n/2)^(2*(area n/5600)) := (Nat.pow_mul _ _ _).symm
      _ ≤ (n/2)^(n/2) := Nat.pow_le_pow_right (by omega) he
      _ ≤ fac n := fac_superexp n
      _ ≤ exactCost n := exactCost_lower _ (by omega)
  · have h1 : fac n ≤ (area n)^(area n) := by
      exact Nat.le_trans (fac_upper n) (Nat.le_trans (Nat.pow_le_pow_left ha n)
        (Nat.pow_le_pow_right (by omega) ha))
    calc
      exactCost n ≤ 350*fac n := exactCost_upper _ (by omega)
      _ ≤ area n * (area n)^(area n) := Nat.mul_le_mul (by omega) h1
      _ = (area n)^(area n+1) := by rw [Nat.pow_succ, Nat.mul_comm]

end Bobbies
