import Init

namespace LocalScheduling

private theorem r2 (x : Int) : x * 2 = x + x := by omega
private theorem l2 (x : Int) : 2 * x = x + x := by omega
private theorem r3 (x : Int) : x * 3 = x + x + x := by omega
private theorem l3 (x : Int) : 3 * x = x + x + x := by omega
private theorem r5 (x : Int) : x * 5 = x + x + x + x + x := by omega
private theorem l5 (x : Int) : 5 * x = x + x + x + x + x := by omega
private theorem r6 (x : Int) : x * 6 = x + x + x + x + x + x := by omega
private theorem l6 (x : Int) : 6 * x = x + x + x + x + x + x := by omega
private theorem r7 (x : Int) : x * 7 = x + x + x + x + x + x + x := by omega
private theorem l7 (x : Int) : 7 * x = x + x + x + x + x + x + x := by omega

-- Expand integer polynomials and solve the resulting linear arithmetic over monomials.
macro "polys" : tactic => `(tactic|
  (simp only [r2,l2,r3,l3,r5,l5,r6,l6,r7,l7,Int.sub_eq_add_neg, Int.pow_succ, Int.pow_zero, Int.mul_one,
    Int.one_mul, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at *
   <;> omega))


def energy : List Int → Int
  | [] => 0
  | x :: xs => x^2 + energy xs

-- The sum of the tangent lines at c lies below the sum of squares.
theorem tangent (xs : List Int) (c : Int) :
    2*c*xs.sum - (xs.length : Int)*c^2 ≤ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    have h := Int.sq_nonneg (x-c)
    simp only [List.sum_cons, List.length_cons, Int.natCast_succ, energy]
    polys

theorem uniform (xs : List Int) (c : Int)
    (mass : xs.sum = (xs.length : Int)*c) :
    (xs.length : Int)*c^2 ≤ energy xs := by
  have h := tangent xs c
  rw [mass] at h
  polys

-- n=r-1, k=2nt. H is the distinguished old load, L the common old load.
-- T is the new load of the machine containing B. Its companions either
-- contribute zero or at least one smallest job of size k.
theorem special (xs : List Int) (n t L H B T : Int)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (len : (xs.length : Int) = n)
    (heavy : H = L+(n+1)*t) (big : B = H-2*n*t)
    (mass : xs.sum = H+n*L-T) (alternatives : T = B ∨ H ≤ T) :
    H^2 + n*L^2 ≤ T^2 + energy xs := by
  rcases alternatives with alone | shares
  · have h := tangent xs (L+2*t)
    rw [len, mass, alone, big, heavy] at h
    rw [alone, big, heavy]
    polys
  · have h := tangent xs L
    rw [len, mass] at h
    have d : 0 ≤ T-H := by omega
    have ht' : 0 ≤ (n+1)*t := Int.mul_nonneg (by omega) (by omega)
    have pos := Int.mul_nonneg d (show 0 ≤ H-L by omega)
    have sq := Int.sq_nonneg (T-H)
    polys

theorem companions (jobs : List Int) (k : Int) (hk : 0 ≤ k)
    (smallest : ∀ a ∈ jobs, k ≤ a) : jobs.sum = 0 ∨ k ≤ jobs.sum := by
  induction jobs with
  | nil => simp
  | cons a xs ih =>
    have ha := smallest a (by simp)
    have tail := ih (fun x hx => smallest x (by simp [hx]))
    simp only [List.sum_cons]
    omega

theorem familyStable (xs companionsOfB : List Int) (n t : Int)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (len : (xs.length : Int) = n)
    (minJob : ∀ a ∈ companionsOfB, 2*n*t ≤ a)
    (mass : xs.sum + ((5*n+1)*t-1 + companionsOfB.sum) =
            ((7*n+1)*t-1) + n*(6*n*t-1)) :
    ((7*n+1)*t-1)^2 + n*(6*n*t-1)^2 ≤
        ((5*n+1)*t-1 + companionsOfB.sum)^2 + energy xs := by
  apply special xs n t (6*n*t-1) ((7*n+1)*t-1) ((5*n+1)*t-1)
    _ hn ht len (by polys) (by polys) (by omega)
  have hk : 0 ≤ 2*n*t := Int.mul_nonneg (by omega) (by omega)
  rcases companions companionsOfB (2*n*t) hk minJob with h | h
  · left; omega
  · right; polys

-- Load conservation excludes a makespan at most 3k-1 in the whole instance.
theorem capacityObstruction (k B : Int) (h : 2*k ≤ B) :
    (k+1)*(3*k-1) < B+k*(3*k) := by polys

-- Exact numerator gap to the fixed-r asymptote, and of that asymptote to 7/6.
theorem ratioIdentities (n t : Int) :
    (7*n+1)*(6*n*t) - (6*n)*((7*n+1)*t-1) = 6*n ∧
    6*(7*n+1)-7*(6*n) = 6 := by constructor <;> polys


theorem sumUpper (xs : List Int) (cap : Int) (h : ∀ a ∈ xs, a ≤ cap) :
    xs.sum ≤ (xs.length : Int)*cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Int.natCast_succ]
    polys

theorem globalLower (xs : List Int) (k B : Int) (large : 2*k ≤ B)
    (len : (xs.length : Int) = k+1) (mass : xs.sum = B+k*(3*k)) :
    ¬ (∀ a ∈ xs, a ≤ 3*k-1) := by
  intro small
  have bound := sumUpper xs (3*k-1) small
  rw [len,mass] at bound
  exact (Int.not_le.mpr (capacityObstruction k B large)) bound

theorem heavyRange (n t : Int) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    2*(2*n*t) ≤ (5*n+1)*t-1 ∧ (5*n+1)*t-1 ≤ 3*(2*n*t) := by
  have h := Int.mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ t by omega)
  constructor <;> polys

-- For any required error 1/q, the ratio gap 1/(6*n*t) is smaller at t=q+1.
theorem arbitrarilyClose (n q : Int) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ∃ t : Int, 1 ≤ t ∧ q < 6*n*t := by
  refine ⟨q+1, by omega, ?_⟩
  have h := Int.mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ q+1 by omega)
  polys

#print axioms globalLower
#print axioms heavyRange
#print axioms arbitrarilyClose

#print axioms tangent
#print axioms uniform
#print axioms familyStable
#print axioms capacityObstruction
#print axioms ratioIdentities
end LocalScheduling
