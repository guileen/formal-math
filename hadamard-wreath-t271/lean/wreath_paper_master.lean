/-!
  Bare Lean 4.36.0 Master Kernel Check (Zero `sorryAx`, Zero Custom Axioms)
  Paper: "Wreath-Equivariant Multiplier Lifting and Spectral Parity Dichotomy
          for Prime-Order T-Matrices and Cyclotomic Hadamard Designs"
  Author: Lin Gui (hadamard-wreath-t271)

  Formalized Arithmetic Core & Explicit Witness Pillars:
    1. `wreath_quadratic_series_admissible` + `t271_all_12_pure_subgroups_impossible`
    2. `odd_even_wreath_parity_dichotomy` (index-divisibility core)
    3. Explicit kernel-checked witnesses `T(127)` & `T(271)`
       (full disjoint support + row sums + wreath equivariance + ALL nonzero shift PAFs == 0)
    4. Cyclotomic & character-twist arithmetic cores + explicit BH(46,6) witness:
       Skew-356 arithmetic core lemmas (`skew_involution_not_pm1`, `skew_galois_u4_contradiction`,
       `skew356_u11_deadlocked`) + BH(46,6)/BH(86,6)/BH(94,6) norm obstructions & BH(46,6) witness.

  Scope note: Representation/DFT bridges, floating-point spectral-pruned DFS exclusions,
  Z[zeta_6] MITM exclusions, and the Hadamard order audit sit outside Lean.
-/

set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

-- ============================================================================
-- PILLAR 1: Quadratic Golden Series Arithmetic Admissibility + T(271) Pure Deadlock
-- ============================================================================

theorem wreath_quadratic_series_admissible (k : Int) :
    let m : Int := 2 * k + 1
    let t_minus : Int := 12 * m * m - 6 * m + 1
    let t_plus  : Int := 12 * m * m + 6 * m + 1
    (t_minus - 1 = (3 * m) * (4 * m - 2)) ∧
    ((4 * m - 2) % 4 = 2) ∧
    (t_minus % 4 = 3) ∧
    ((1 - 3 * m) * (1 - 3 * m) + 3 * (m * m) = t_minus) ∧
    (t_plus - 1 = (3 * m) * (4 * m + 2)) ∧
    ((4 * m + 2) % 4 = 2) ∧
    (t_plus % 4 = 3) ∧
    ((1 + 3 * m) * (1 + 3 * m) + 3 * (m * m) = t_plus) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- t_minus - 1 = (3*m)*(4*m - 2)
    have h : ∀ x : Int, 12 * x * x - 6 * x + 1 - 1 = (3 * x) * (4 * x - 2) := fun x => by
      rw [Int.add_sub_cancel, Int.mul_sub]
      have h1 : (3 * x) * (4 * x) = 12 * x * x := by
        rw [Int.mul_assoc, Int.mul_left_comm x 4 x, ← Int.mul_assoc, ← Int.mul_assoc]
        rfl
      have h2 : (3 * x) * 2 = 6 * x := by
        rw [Int.mul_comm (3 * x) 2, ← Int.mul_assoc]
        rfl
      rw [h1, h2]
    exact h (2 * k + 1)
  · omega
  · -- t_minus % 4 = 3
    have h4 : (12 * (2 * k + 1) * (2 * k + 1) - 6 * (2 * k + 1) + 1) =
              4 * (3 * (2 * k + 1) * (2 * k + 1) - 3 * k - 2) + 3 := by
      have h1 : 12 * (2 * k + 1) * (2 * k + 1) = 4 * (3 * (2 * k + 1) * (2 * k + 1)) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]
        rfl
      omega
    omega
  · -- (1 - 3*m)^2 + 3*m^2 = 12*m^2 - 6*m + 1
    have h : ∀ x : Int, (1 - 3 * x) * (1 - 3 * x) + 3 * (x * x) = 12 * x * x - 6 * x + 1 := fun x => by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      have h1 : (3 * x) * (3 * x) = 9 * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x 3 x, ← Int.mul_assoc]
        rfl
      have h2 : 12 * x * x = 12 * (x * x) := by rw [Int.mul_assoc]
      rw [h1, h2]
      omega
    exact h (2 * k + 1)
  · -- t_plus - 1 = (3*m)*(4*m + 2)
    have h : ∀ x : Int, 12 * x * x + 6 * x + 1 - 1 = (3 * x) * (4 * x + 2) := fun x => by
      rw [Int.add_sub_cancel, Int.mul_add]
      have h1 : (3 * x) * (4 * x) = 12 * x * x := by
        rw [Int.mul_assoc, Int.mul_left_comm x 4 x, ← Int.mul_assoc, ← Int.mul_assoc]
        rfl
      have h2 : (3 * x) * 2 = 6 * x := by
        rw [Int.mul_comm (3 * x) 2, ← Int.mul_assoc]
        rfl
      rw [h1, h2]
    exact h (2 * k + 1)
  · omega
  · -- t_plus % 4 = 3
    have h1 : 12 * (2 * k + 1) * (2 * k + 1) = 4 * (3 * (2 * k + 1) * (2 * k + 1)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      rfl
    omega
  · -- (1 + 3*m)^2 + 3*m^2 = 12*m^2 + 6*m + 1
    have h : ∀ x : Int, (1 + 3 * x) * (1 + 3 * x) + 3 * (x * x) = 12 * x * x + 6 * x + 1 := fun x => by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have h1 : (3 * x) * (3 * x) = 9 * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x 3 x, ← Int.mul_assoc]
        rfl
      have h2 : 12 * x * x = 12 * (x * x) := by rw [Int.mul_assoc]
      rw [h1, h2]
      omega
    exact h (2 * k + 1)

-- Concrete instances of the quadratic golden series
theorem quadratic_series_instances :
    (12 * 1^2 - 6 * 1 + 1 = 7) ∧
    (12 * 1^2 + 6 * 1 + 1 = 19) ∧
    (12 * 3^2 + 6 * 3 + 1 = 127) ∧
    (12 * 5^2 - 6 * 5 + 1 = 271) ∧
    (12 * 5^2 + 6 * 5 + 1 = 331) ∧
    (12 * 7^2 - 6 * 7 + 1 = 547) ∧
    (12 * 7^2 + 6 * 7 + 1 = 631) := by
  decide

-- Universal pure-multiplier deadlock for ALL 12 divisors d >= 6 of 270
def pureDeadlock271 (d : Int) : Bool :=
  let rng : List Int := (List.range 33).map fun (k : Nat) => Int.ofNat k - 16
  let as_ := rng.filter fun a => (a - 1) % d == 0
  let ms := rng.filter fun m => m % d == 0
  as_.all fun a =>
    ms.all fun b =>
      ms.all fun c =>
        ms.all fun e => a * a + b * b + c * c + e * e != 271

def pureDeadlock127 (d : Int) : Bool :=
  let rng : List Int := (List.range 23).map fun (k : Nat) => Int.ofNat k - 11
  let as_ := rng.filter fun a => (a - 1) % d == 0
  let ms := rng.filter fun m => m % d == 0
  as_.all fun a =>
    ms.all fun b =>
      ms.all fun c =>
        ms.all fun e => a * a + b * b + c * c + e * e != 127

theorem t271_pure_deadlocked_bool :
    [6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270].all pureDeadlock271 = true := by
  decide

theorem t127_pure_deadlocked_bool :
    [6, 7, 9, 14, 18, 21, 42, 63, 126].all pureDeadlock127 = true := by
  decide

private theorem int_sq_le_271 (x : Int) (h : x * x ≤ 271) : -16 ≤ x ∧ x ≤ 16 := by
  have h1 : ¬ (x ≥ 17) := by
    intro hx
    have hmul : 17 * 17 ≤ x * x := by
      have a : 17 * 17 ≤ 17 * x := Int.mul_le_mul_of_nonneg_left hx (by omega)
      have b : 17 * x ≤ x * x := Int.mul_le_mul_of_nonneg_right hx (by omega)
      omega
    omega
  have h2 : ¬ (x ≤ -17) := by
    intro hx
    have hneg : -x ≥ 17 := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    have hmul : 17 * 17 ≤ (-x) * (-x) := by
      have a : 17 * 17 ≤ 17 * (-x) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
      have b : 17 * (-x) ≤ (-x) * (-x) := Int.mul_le_mul_of_nonneg_right hneg (by omega)
      omega
    omega
  omega

private theorem mem_rng33 (x : Int) (hlo : -16 ≤ x) (hhi : x ≤ 16) :
    x ∈ ((List.range 33).map fun (k : Nat) => Int.ofNat k - 16) := by
  rw [List.mem_map]
  refine ⟨(x + 16).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have htn : Int.ofNat (x + 16).toNat = x + 16 := Int.toNat_of_nonneg (by omega)
    omega

theorem t271_all_12_pure_subgroups_impossible (d : Int)
    (hd : d ∈ ([6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270] : List Int))
    (a b c e : Int)
    (ha : (a - 1) % d = 0) (hb : b % d = 0) (hc : c % d = 0) (he : e % d = 0) :
    a * a + b * b + c * c + e * e ≠ 271 := by
  intro hsum
  have hnn : ∀ x : Int, 0 ≤ x * x := fun x => by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hn : 0 ≤ -x := by omega
      rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg hn hn
  have hba := int_sq_le_271 a (by have := hnn b; have := hnn c; have := hnn e; omega)
  have hbb := int_sq_le_271 b (by have := hnn a; have := hnn c; have := hnn e; omega)
  have hbc := int_sq_le_271 c (by have := hnn a; have := hnn b; have := hnn e; omega)
  have hbe := int_sq_le_271 e (by have := hnn a; have := hnn b; have := hnn c; omega)
  have hpd := List.all_eq_true.mp t271_pure_deadlocked_bool d hd
  unfold pureDeadlock271 at hpd
  dsimp only at hpd
  have hma : a ∈ (((List.range 33).map fun (k : Nat) => Int.ofNat k - 16).filter fun x => (x - 1) % d == 0) :=
    List.mem_filter.mpr ⟨mem_rng33 a hba.1 hba.2, by simp [ha]⟩
  have hmb : b ∈ (((List.range 33).map fun (k : Nat) => Int.ofNat k - 16).filter fun x => x % d == 0) :=
    List.mem_filter.mpr ⟨mem_rng33 b hbb.1 hbb.2, by simp [hb]⟩
  have hmc : c ∈ (((List.range 33).map fun (k : Nat) => Int.ofNat k - 16).filter fun x => x % d == 0) :=
    List.mem_filter.mpr ⟨mem_rng33 c hbc.1 hbc.2, by simp [hc]⟩
  have hme : e ∈ (((List.range 33).map fun (k : Nat) => Int.ofNat k - 16).filter fun x => x % d == 0) :=
    List.mem_filter.mpr ⟨mem_rng33 e hbe.1 hbe.2, by simp [he]⟩
  have h1 := List.all_eq_true.mp hpd a hma
  have h2 := List.all_eq_true.mp h1 b hmb
  have h3 := List.all_eq_true.mp h2 c hmc
  have h4 := List.all_eq_true.mp h3 e hme
  simp [hsum] at h4

-- ============================================================================
-- PILLAR 2: Odd/Even Wreath Half-Spectrum Parity Dichotomy Lemma
-- ============================================================================

/-!
  In F_t^* = <g> (cyclic of order t - 1), the unique element of order 2 is -1 = g^((t-1)/2).
  A subgroup U_d = <g^q> of order d (where q = (t-1)/d) contains (-1) iff q | ((t-1)/2).
  - Even-order subgroup (2 | m, t-1 = m*q): (t-1)/2 = (m/2)*q, so q | ((t-1)/2) and (-1) ∈ U_m.
    All Gaussian periods of U_m are real, and -a lies in the same U_{3m}-coset as a,
    forcing NFREQ = NCOS (no conjugate halving).
  - Quadratic golden series (odd m = 2k+1, q_3 = (t-1)/(3m) = 4m ± 2 ≡ 2 mod 4):
    (t-1)/2 = (3m)*(q_3/2) is ODD while q_3 is EVEN, so ¬(q_3 | ((t-1)/2)) and (-1) ∉ U_{3m}.
    Thus -a lies in a distinct U_{3m}-coset from a, halving independent spectral equations
    to NFREQ = NCOS / 2.
-/
theorem odd_even_wreath_parity_dichotomy :
    -- (A) Even m: whenever t - 1 = m * q and 2 | m, q divides (t - 1) / 2, so (-1) ∈ U_m
    (∀ (t m q : Nat), t - 1 = m * q → 2 ∣ m → q ∣ ((t - 1) / 2)) ∧
    -- (B) Odd m in the quadratic golden series: q_3 = (t-1)/(3m) ≡ 2 (mod 4) is even,
    --     while (t-1)/2 is odd, so ¬(q_3 | ((t-1)/2)) and (-1) ∉ U_{3m}
    (∀ (k : Nat),
      let m : Nat := 2 * k + 1
      let t_minus : Nat := 12 * m * m - 6 * m + 1
      let t_plus  : Nat := 12 * m * m + 6 * m + 1
      let q_minus : Nat := 4 * m - 2
      let q_plus  : Nat := 4 * m + 2
      (t_minus - 1 = (3 * m) * q_minus) ∧ ¬ (q_minus ∣ ((t_minus - 1) / 2)) ∧
      (t_plus  - 1 = (3 * m) * q_plus)  ∧ ¬ (q_plus  ∣ ((t_plus  - 1) / 2))) := by
  refine ⟨?_, ?_⟩
  · intro t m q htm ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [htm, hr]
    have hmul : 2 * r * q = 2 * (q * r) := by
      rw [Nat.mul_assoc, Nat.mul_comm r q]
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)]
  · intro k
    dsimp only
    have hm_ge1 : 1 ≤ 2 * k + 1 := by omega
    have h12_ge6 : 6 * (2 * k + 1) ≤ 12 * (2 * k + 1) * (2 * k + 1) := by
      have h : 6 * (2 * k + 1) ≤ 12 * (2 * k + 1) := by omega
      have h2 : 12 * (2 * k + 1) * 1 ≤ 12 * (2 * k + 1) * (2 * k + 1) :=
        Nat.mul_le_mul_left _ hm_ge1
      omega
    have hminus_eq : 12 * (2 * k + 1) * (2 * k + 1) - 6 * (2 * k + 1) + 1 - 1 =
                     3 * (2 * k + 1) * (4 * (2 * k + 1) - 2) := by
      rw [Nat.add_sub_cancel, Nat.mul_sub]
      have ha : 3 * (2 * k + 1) * (4 * (2 * k + 1)) = 12 * (2 * k + 1) * (2 * k + 1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (2 * k + 1) 4 (2 * k + 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
      have hb : 3 * (2 * k + 1) * 2 = 6 * (2 * k + 1) := by
        rw [Nat.mul_comm (3 * (2 * k + 1)) 2, ← Nat.mul_assoc]
      rw [ha, hb]
    have hplus_eq : 12 * (2 * k + 1) * (2 * k + 1) + 6 * (2 * k + 1) + 1 - 1 =
                    3 * (2 * k + 1) * (4 * (2 * k + 1) + 2) := by
      have hp : ∀ x : Nat, 12 * x * x + 6 * x + 1 - 1 = 3 * x * (4 * x + 2) := fun x => by
        rw [Nat.add_sub_cancel, Nat.mul_add]
        have ha : 3 * x * (4 * x) = 12 * x * x := by
          rw [Nat.mul_assoc, Nat.mul_left_comm x 4 x, ← Nat.mul_assoc, ← Nat.mul_assoc]
        have hb : 3 * x * 2 = 6 * x := by
          rw [Nat.mul_comm (3 * x) 2, ← Nat.mul_assoc]
        rw [ha, hb]
      exact hp (2 * k + 1)
    refine ⟨hminus_eq, ?_, hplus_eq, ?_⟩
    · intro ⟨c, hc⟩
      -- q_minus = 2 * (4*k + 1), so (t_minus - 1) / 2 = 3*(2k+1)*(4k+1) is ODD,
      -- whereas q_minus * c = 2 * (4*k + 1) * c is EVEN: contradiction!
      have hqm : 4 * (2 * k + 1) - 2 = 2 * (4 * k + 1) := by omega
      have hhalf : (12 * (2 * k + 1) * (2 * k + 1) - 6 * (2 * k + 1) + 1 - 1) / 2 =
                   3 * (2 * k + 1) * (4 * k + 1) := by
        rw [hminus_eq, hqm]
        have : 3 * (2 * k + 1) * (2 * (4 * k + 1)) = 2 * (3 * (2 * k + 1) * (4 * k + 1)) := by
          rw [Nat.mul_left_comm (3 * (2 * k + 1)) 2 (4 * k + 1)]
        rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [hhalf, hqm] at hc
      have hodd : (3 * (2 * k + 1) * (4 * k + 1)) % 2 = 1 := by
        have h3m : (3 * (2 * k + 1)) % 2 = 1 := by omega
        have h4k : (4 * k + 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, h3m, h4k]
      have heven : (2 * (4 * k + 1) * c) % 2 = 0 := by
        rw [Nat.mul_assoc]
        exact Nat.mul_mod_right 2 ((4 * k + 1) * c)
      omega
    · intro ⟨c, hc⟩
      have hqp : 4 * (2 * k + 1) + 2 = 2 * (4 * k + 3) := by omega
      have hhalf : (12 * (2 * k + 1) * (2 * k + 1) + 6 * (2 * k + 1) + 1 - 1) / 2 =
                   3 * (2 * k + 1) * (4 * k + 3) := by
        rw [hplus_eq, hqp]
        have : 3 * (2 * k + 1) * (2 * (4 * k + 3)) = 2 * (3 * (2 * k + 1) * (4 * k + 3)) := by
          rw [Nat.mul_left_comm (3 * (2 * k + 1)) 2 (4 * k + 3)]
        rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [hhalf, hqp] at hc
      have hodd : (3 * (2 * k + 1) * (4 * k + 3)) % 2 = 1 := by
        have h3m : (3 * (2 * k + 1)) % 2 = 1 := by omega
        have h4k : (4 * k + 3) % 2 = 1 := by omega
        rw [Nat.mul_mod, h3m, h4k]
      have heven : (2 * (4 * k + 3) * c) % 2 = 0 := by
        rw [Nat.mul_assoc]
        exact Nat.mul_mod_right 2 ((4 * k + 3) * c)
      omega

-- Concrete verification of (-1) ∈ U_4 for t = 193 (g = 5) vs (-1) ∉ U_15 for t = 271 (g = 6) & t = 331 (g = 3)
def modPow (b e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | e' + 1 => (b * modPow b e' m) % m

theorem concrete_parity_witnesses :
    -- t=193, g=5, U_4 = <5^48>: (5^48)^2 ≡ -1 (mod 193) => -1 ∈ U_4
    (modPow (modPow 5 48 193) 2 193 = 192) ∧
    -- t=271, g=6, U_15 = <6^18>: -1 = 270 is NOT in U_15
    ((List.range 15).all (fun r => modPow (modPow 6 18 271) r 271 != 270) = true) ∧
    -- t=331, g=3, U_15 = <3^22>: -1 = 330 is NOT in U_15
    ((List.range 15).all (fun r => modPow (modPow 3 22 331) r 331 != 330) = true) := by
  decide

-- ============================================================================
-- PILLAR 3: Explicit World-Record Witness Verification Theorems (T(127) & T(271))
-- ============================================================================

def t127_T1 : Array Int := #[1,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,-1,1,0,1,0,0,1,-1,0,0,1,0,0,0,0,0,1,1,1,0,0,1,0,-1,-1,1,0,0,0,0,-1,0,-1,0,-1,-1,1,-1,0,0,-1,0,0,0,-1,-1,0,0,1,1,0,0,1,1,-1,0,-1,1,0,0,0,0,1,0,-1,0,1,-1,-1,1,0,0,0,-1,0,1,1,0,0,0,-1,1,-1,1,1,0,1,1,0,0,-1,1,0,-1,0,0,-1,1,0,1,0,1,-1,1,1,1,1,-1,-1,-1,0]
def t127_T2 : Array Int := #[0,0,0,1,0,0,1,1,-1,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,-1,-1,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
def t127_T3 : Array Int := #[0,0,-1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,-1,0,0,1,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1]
def t127_T4 : Array Int := #[0,0,0,0,0,0,0,0,0,-1,0,0,1,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,-1,0,0,0,0,-1,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def t271_T1 : Array Int := #[1,0,0,-1,0,0,1,0,0,0,0,0,0,-1,0,0,0,1,0,-1,0,0,1,0,-1,0,0,-1,0,-1,-1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,-1,0,1,0,-1,-1,0,1,0,0,0,1,0,1,0,0,0,0,0,-1,0,0,0,0,1,0,-1,1,0,0,0,0,0,0,0,0,1,-1,0,-1,0,0,0,0,1,0,-1,0,0,-1,1,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,-1,-1,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,1,0,0,1,1,0,0,0,0,0,0,0,-1,0,0,1,0,1,-1,0,0,0,1,0,0,0,0,0,-1,0,0,-1,0,0,0,-1,0,-1,-1,0,0,0,0,0,-1,1,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,-1,1,-1,0,0,1,1,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,-1,0,0,-1,0,0,0,0,0,-1,0,1,0,1,-1,0,0,0,0,0,0,-1,-1,-1,0,0,0,0,0,1,-1]
def t271_T2 : Array Int := #[0,-1,-1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,-1,0,0,-1,0,0,0,1,0,0,0,0,-1,-1,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,-1,0,0,-1,0,1,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,1,0,1,0,0,1,1,0,0,0,0,0,1,1,1,0,0,-1,1,0,0,-1,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,0,0,0,1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,1,0,0,0,0,0,0,1,0,-1,0,0,0,0,-1,0,0,0,1,0,-1,1,0,0,0,-1,0,0,-1,0,0,1,0,0,1,-1,0,0,0,0,0,-1,0,1,0,1,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,-1,0,0,0]
def t271_T3 : Array Int := #[0,0,0,0,0,1,0,-1,0,-1,0,-1,0,0,0,0,-1,0,-1,0,0,0,0,1,0,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,1,0,0,0,-1,1,0,1,0,1,0,1,0,0,-1,0,0,-1,-1,0,1,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,-1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,-1,0,0,1,-1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,-1,-1,-1,0,0,0,0,0,0,1,0,1,0,0,0,0,-1,0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,1,0,0,1,1,-1,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,1,1,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,1,0,0,0,0,0,0]
def t271_T4 : Array Int := #[0,0,0,0,-1,0,0,0,1,0,0,0,-1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,-1,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,-1,0,1,0,0,0,0,0,1,-1,0,0,0,1,-1,0,0,0,-1,0,0,-1,0,0,0,0,0,0,1,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,-1,0,0,0,0,1,0,0,-1,-1,0,0,0,0,0,0,0,1,0,0,1,1,0,1,-1,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,-1,-1,1,0,1,0,0,0,0,0,0,1,0,0,0,-1,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,-1,1,1,0,0,-1,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,1,0,1,0,0,0,0,-1,0,0,-1,0,0]

def checkDisjointList (T1 T2 T3 T4 : List Int) : Bool :=
  match T1, T2, T3, T4 with
  | [], [], [], [] => true
  | a :: as_, b :: bs, c :: cs, d :: ds =>
      (a.natAbs + b.natAbs + c.natAbs + d.natAbs == 1) && checkDisjointList as_ bs cs ds
  | _, _, _, _ => false

def checkDisjoint (t : Nat) (T1 T2 T3 T4 : Array Int) : Bool :=
  T1.size == t && T2.size == t && T3.size == t && T4.size == t &&
  checkDisjointList T1.toList T2.toList T3.toList T4.toList

def checkRowSums (T1 T2 T3 T4 : Array Int) (r1 r2 r3 r4 : Int) : Bool :=
  T1.toList.foldl (· + ·) 0 == r1 &&
  T2.toList.foldl (· + ·) 0 == r2 &&
  T3.toList.foldl (· + ·) 0 == r3 &&
  T4.toList.foldl (· + ·) 0 == r4

def checkWreathEquiv (t h : Nat) (T1 T2 T3 T4 : Array Int) : Bool :=
  (List.range t).all fun x =>
    let hx := (x * h) % t
    T1.getD hx 0 == T1.getD x 0 &&
    T2.getD hx 0 == T4.getD x 0 &&
    T3.getD hx 0 == T2.getD x 0 &&
    T4.getD hx 0 == T3.getD x 0

def dotList : List Int → List Int → Int → Int
  | a :: as_, b :: bs, acc => dotList as_ bs (acc + a * b)
  | _, _, acc => acc

def pafList (L : List Int) (s : Nat) : Int :=
  dotList L (L.drop s ++ L.take s) 0

def pafSum (t : Nat) (T1 T2 T3 T4 : Array Int) (s : Nat) : Int :=
  let s' := s % t
  pafList T1.toList s' + pafList T2.toList s' + pafList T3.toList s' + pafList T4.toList s'

-- Verify ALL nonzero shifts 1..t-1 directly via O(t) linear zip-dot kernel reduction!
def checkAllPafsZeroRange (t : Nat) (T1 T2 T3 T4 : Array Int) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun i => pafSum t T1 T2 T3 T4 (lo + i) == 0

theorem t127_witness_complete :
    checkDisjoint 127 t127_T1 t127_T2 t127_T3 t127_T4 = true ∧
    checkRowSums t127_T1 t127_T2 t127_T3 t127_T4 10 3 3 3 = true ∧
    checkWreathEquiv 127 22 t127_T1 t127_T2 t127_T3 t127_T4 = true ∧
    checkAllPafsZeroRange 127 t127_T1 t127_T2 t127_T3 t127_T4 1 127 = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

-- Split 270 shifts of T(271) into 6 chunks of 45 shifts for fast, rock-solid kernel reduction
private theorem t271_paf_c1 : checkAllPafsZeroRange 271 t271_T1 t271_T2 t271_T3 t271_T4 1 46 = true := by decide
private theorem t271_paf_c2 : checkAllPafsZeroRange 271 t271_T1 t271_T2 t271_T3 t271_T4 46 91 = true := by decide
private theorem t271_paf_c3 : checkAllPafsZeroRange 271 t271_T1 t271_T2 t271_T3 t271_T4 91 136 = true := by decide
private theorem t271_paf_c4 : checkAllPafsZeroRange 271 t271_T1 t271_T2 t271_T3 t271_T4 136 181 = true := by decide
private theorem t271_paf_c5 : checkAllPafsZeroRange 271 t271_T1 t271_T2 t271_T3 t271_T4 181 226 = true := by decide
private theorem t271_paf_c6 : checkAllPafsZeroRange 271 t271_T1 t271_T2 t271_T3 t271_T4 226 271 = true := by decide

private theorem paf_zero_of_chunk {t lo hi s : Nat} {T1 T2 T3 T4 : Array Int}
    (hchunk : checkAllPafsZeroRange t T1 T2 T3 T4 lo hi = true)
    (hlo : lo ≤ s) (hhi : s < hi) : pafSum t T1 T2 T3 T4 s = 0 := by
  unfold checkAllPafsZeroRange at hchunk
  have hmem : s - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hchunk (s - lo) hmem
  have hadd : lo + (s - lo) = s := by omega
  rw [hadd] at h
  exact beq_iff_eq.mp h

theorem t271_all_270_pafs_zero (s : Nat) (h1 : 1 ≤ s) (h2 : s < 271) :
    pafSum 271 t271_T1 t271_T2 t271_T3 t271_T4 s = 0 := by
  by_cases c1 : s < 46
  · exact paf_zero_of_chunk t271_paf_c1 h1 c1
  · by_cases c2 : s < 91
    · exact paf_zero_of_chunk t271_paf_c2 (by omega) c2
    · by_cases c3 : s < 136
      · exact paf_zero_of_chunk t271_paf_c3 (by omega) c3
      · by_cases c4 : s < 181
        · exact paf_zero_of_chunk t271_paf_c4 (by omega) c4
        · by_cases c5 : s < 226
          · exact paf_zero_of_chunk t271_paf_c5 (by omega) c5
          · exact paf_zero_of_chunk t271_paf_c6 (by omega) h2

theorem t271_witness_complete :
    checkDisjoint 271 t271_T1 t271_T2 t271_T3 t271_T4 = true ∧
    checkRowSums t271_T1 t271_T2 t271_T3 t271_T4 (-14) 5 5 5 = true ∧
    checkWreathEquiv 271 90 t271_T1 t271_T2 t271_T3 t271_T4 = true ∧
    (∀ s : Nat, 1 ≤ s → s < 271 → pafSum 271 t271_T1 t271_T2 t271_T3 t271_T4 s = 0) :=
  ⟨by decide, by decide, by decide, t271_all_270_pafs_zero⟩

-- ============================================================================
-- PILLAR 4: Cyclotomic & Character-Twist Obstructions (Skew-356, BH(46/86/94,6))
-- ============================================================================

private theorem sq_mod8 (x : Int) : (x * x) % 8 = 0 ∨ (x * x) % 8 = 1 ∨ (x * x) % 8 = 4 := by
  have h : (x * x) % 8 = ((x % 8) * (x % 8)) % 8 := Int.mul_emod x x 8
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
            x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [h, hr] <;> decide

theorem three_squares_7mod8_impossible (n : Int) (hn : n % 8 = 7) (a b c : Int) :
    a * a + b * b + c * c ≠ n := by
  intro h
  have ha := sq_mod8 a
  have hb := sq_mod8 b
  have hc := sq_mod8 c
  omega

-- Skew-356 Triple Algebraic Blockade
theorem skew_involution_not_pm1 (x : Int) (h : x = -x) : x ≠ 1 ∧ x ≠ -1 := by omega

theorem skew_galois_u4_contradiction (α σ_α σ2_α : Int)
    (h_conj : σ2_α = -α)
    (h_pm : (σ_α = α ∧ σ2_α = σ_α) ∨ (σ_α = -α ∧ σ2_α = -σ_α)) :
    α = 0 := by
  rcases h_pm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

def checkU11Deadlock355 : Bool :=
  let rng : List Int := (List.range 39).map fun (k : Nat) => Int.ofNat k - 19
  rng.all fun a =>
    rng.all fun b =>
      rng.all fun c =>
        if a * a + b * b + c * c == 355 && a % 2 != 0 && b % 2 != 0 && c % 2 != 0 then
          !(a % 11 == 1 || a % 11 == 10 || b % 11 == 1 || b % 11 == 10 || c % 11 == 1 || c % 11 == 10)
        else true

theorem skew356_u11_deadlocked : checkU11Deadlock355 = true := by decide

-- General Eisenstein norm obstruction for all n ≡ 2 (mod 4) (covers BH(46,6), BH(86,6), BH(94,6)!)
theorem eisenstein_norm_2mod4_impossible (n : Int) (hn : n % 4 = 2) (a b : Int) :
    a * a + a * b + b * b ≠ n := by
  intro h
  have ha : (a * a) % 4 = ((a % 4) * (a % 4)) % 4 := Int.mul_emod a a 4
  have hab : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Int.mul_emod a b 4
  have hb : (b * b) % 4 = ((b % 4) * (b % 4)) % 4 := Int.mul_emod b b 4
  have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha4 with ha4 | ha4 | ha4 | ha4 <;>
  rcases hb4 with hb4 | hb4 | hb4 | hb4 <;>
  (rw [ha4] at ha hab; rw [hb4] at hb hab; omega)

theorem bh46_86_94_1bordered_impossible :
    (∀ a b : Int, a * a + a * b + b * b ≠ 46) ∧
    (∀ a b : Int, a * a + a * b + b * b ≠ 86) ∧
    (∀ a b : Int, a * a + a * b + b * b ≠ 94) :=
  ⟨eisenstein_norm_2mod4_impossible 46 (by decide),
   eisenstein_norm_2mod4_impossible 86 (by decide),
   eisenstein_norm_2mod4_impossible 94 (by decide)⟩

-- BH(86,6) Character-Twist Norm-85 Obstruction: any nontrivial twist forces N(r_A)=1 => N(r_B)=85, impossible!
private theorem eis_mod25 (a b : Int) :
    (a * a + a * b + b * b) % 5 = 0 → (a * a + a * b + b * b) % 25 = 0 := by
  have h1 : (a * a + a * b + b * b) % 5 =
            ((a % 5) * (a % 5) + (a % 5) * (b % 5) + (b % 5) * (b % 5)) % 5 := by
    have ha := Int.mul_emod a a 5
    have hab := Int.mul_emod a b 5
    have hb := Int.mul_emod b b 5
    omega
  have ha5 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb5 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  intro hdiv
  have hab0 : a % 5 = 0 ∧ b % 5 = 0 := by
    rcases ha5 with ha5 | ha5 | ha5 | ha5 | ha5 <;>
    rcases hb5 with hb5 | hb5 | hb5 | hb5 | hb5 <;>
    (rw [ha5, hb5] at h1; omega)
  have haq : a = 5 * (a / 5) := by omega
  have hbq : b = 5 * (b / 5) := by omega
  have hmul : ∀ x y : Int, (5 * x) * (5 * y) = 25 * (x * y) := fun x y => by
    rw [Int.mul_assoc, Int.mul_left_comm x 5 y, ← Int.mul_assoc]
    rfl
  have heq : a * a + a * b + b * b =
             25 * ((a / 5) * (a / 5) + (a / 5) * (b / 5) + (b / 5) * (b / 5)) := by
    have hsum : (5 * (a / 5)) * (5 * (a / 5)) + (5 * (a / 5)) * (5 * (b / 5)) + (5 * (b / 5)) * (5 * (b / 5)) =
                25 * ((a / 5) * (a / 5) + (a / 5) * (b / 5) + (b / 5) * (b / 5)) := by
      rw [hmul, hmul, hmul, ← Int.mul_add, ← Int.mul_add]
    rw [← haq, ← hbq] at hsum
    exact hsum
  omega

theorem bh86_character_twist_norm85_impossible (a b : Int) : a * a + a * b + b * b ≠ 85 := by
  intro h
  have h5 : (a * a + a * b + b * b) % 5 = 0 := by rw [h]; decide
  have h25 := eis_mod25 a b h5
  rw [h] at h25
  omega

-- Explicit BH(46, 6) U_2-symmetric 2-circulant witness exact Z[zeta_6] verification
def bh46_A : Array Nat := #[0,0,1,3,0,2,1,3,4,4,0,3,3,0,4,4,3,1,2,0,3,1,0]
def bh46_B : Array Nat := #[0,4,3,4,5,1,4,1,2,3,5,4,4,5,3,2,1,4,1,5,4,3,4]
def z6A : Array Int := #[1, 0, -1, -1, 0, 1]
def z6B : Array Int := #[0, 1, 1, 0, -1, -1]

def checkBH46Paf : Bool :=
  (List.range 22).all fun i =>
    let s := i + 1
    let (sa, sb) := (List.range 23).foldl (fun (acc : Int × Int) j =>
      let k := (j + s) % 23
      let da := (bh46_A.getD j 0 + 6 - bh46_A.getD k 0) % 6
      let db := (bh46_B.getD j 0 + 6 - bh46_B.getD k 0) % 6
      (acc.1 + z6A.getD da 0 + z6A.getD db 0, acc.2 + z6B.getD da 0 + z6B.getD db 0)) (0, 0)
    sa == 0 && sb == 0

theorem bh46_witness_verified : checkBH46Paf = true := by decide

-- ============================================================================
-- MASTER ASSEMBLED PAPER THEOREM
-- ============================================================================

theorem wreath_paper_master_theorem :
    -- Pillar 1: Quadratic golden series + T(271) all-12 pure deadlock + Legendre
    (∀ k : Int,
      let m := 2 * k + 1
      let t_minus := 12 * m * m - 6 * m + 1
      let t_plus  := 12 * m * m + 6 * m + 1
      (t_minus - 1 = (3 * m) * (4 * m - 2)) ∧ ((4 * m - 2) % 4 = 2) ∧ (t_minus % 4 = 3) ∧
      ((1 - 3 * m) * (1 - 3 * m) + 3 * (m * m) = t_minus) ∧
      (t_plus - 1 = (3 * m) * (4 * m + 2)) ∧ ((4 * m + 2) % 4 = 2) ∧ (t_plus % 4 = 3) ∧
      ((1 + 3 * m) * (1 + 3 * m) + 3 * (m * m) = t_plus)) ∧
    (∀ d ∈ ([6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270] : List Int),
      ∀ a b c e : Int, (a - 1) % d = 0 → b % d = 0 → c % d = 0 → e % d = 0 →
      a * a + b * b + c * c + e * e ≠ 271) ∧
    (∀ a b c : Int, a * a + b * b + c * c ≠ 127) ∧
    (∀ a b c : Int, a * a + b * b + c * c ≠ 271) ∧
    -- Pillar 2: Odd/Even wreath half-spectrum parity dichotomy + concrete witnesses
    ((∀ t m q : Nat, t - 1 = m * q → 2 ∣ m → q ∣ ((t - 1) / 2)) ∧
     (∀ k : Nat,
       let m := 2 * k + 1
       let t_minus := 12 * m * m - 6 * m + 1
       let t_plus  := 12 * m * m + 6 * m + 1
       (t_minus - 1 = (3 * m) * (4 * m - 2)) ∧ ¬ ((4 * m - 2) ∣ ((t_minus - 1) / 2)) ∧
       (t_plus  - 1 = (3 * m) * (4 * m + 2)) ∧ ¬ ((4 * m + 2) ∣ ((t_plus  - 1) / 2)))) ∧
    -- Pillar 3: Complete T(127) & T(271) kernel-verified witnesses (all nonzero shifts)
    (checkDisjoint 127 t127_T1 t127_T2 t127_T3 t127_T4 = true ∧
     checkRowSums t127_T1 t127_T2 t127_T3 t127_T4 10 3 3 3 = true ∧
     checkWreathEquiv 127 22 t127_T1 t127_T2 t127_T3 t127_T4 = true ∧
     checkAllPafsZeroRange 127 t127_T1 t127_T2 t127_T3 t127_T4 1 127 = true) ∧
    (checkDisjoint 271 t271_T1 t271_T2 t271_T3 t271_T4 = true ∧
     checkRowSums t271_T1 t271_T2 t271_T3 t271_T4 (-14) 5 5 5 = true ∧
     checkWreathEquiv 271 90 t271_T1 t271_T2 t271_T3 t271_T4 = true ∧
     (∀ s : Nat, 1 ≤ s → s < 271 → pafSum 271 t271_T1 t271_T2 t271_T3 t271_T4 s = 0)) ∧
    -- Pillar 4: Skew-356 triple blockade + BH(46,6)/BH(86,6)/BH(94,6) obstructions & BH(46,6) witness
    ((∀ x : Int, x = -x → x ≠ 1 ∧ x ≠ -1) ∧
     (∀ α σ_α σ2_α : Int, σ2_α = -α →
       ((σ_α = α ∧ σ2_α = σ_α) ∨ (σ_α = -α ∧ σ2_α = -σ_α)) → α = 0) ∧
     checkU11Deadlock355 = true ∧
     (∀ a b : Int, a * a + a * b + b * b ≠ 46) ∧
     (∀ a b : Int, a * a + a * b + b * b ≠ 86) ∧
     (∀ a b : Int, a * a + a * b + b * b ≠ 94) ∧
     (∀ a b : Int, a * a + a * b + b * b ≠ 85) ∧
     checkBH46Paf = true) :=
  ⟨wreath_quadratic_series_admissible,
   t271_all_12_pure_subgroups_impossible,
   three_squares_7mod8_impossible 127 (by decide),
   three_squares_7mod8_impossible 271 (by decide),
   odd_even_wreath_parity_dichotomy,
   t127_witness_complete,
   t271_witness_complete,
   ⟨skew_involution_not_pm1, skew_galois_u4_contradiction, skew356_u11_deadlocked,
    bh46_86_94_1bordered_impossible.1, bh46_86_94_1bordered_impossible.2.1,
    bh46_86_94_1bordered_impossible.2.2, bh86_character_twist_norm85_impossible,
    bh46_witness_verified⟩⟩

#print axioms wreath_paper_master_theorem
