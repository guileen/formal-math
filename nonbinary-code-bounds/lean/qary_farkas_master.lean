/-
  ===============================================================================
  Bare Lean 4.36.0 Master Zero-Axiom Kernel Check (q = 3, 4, 5 Non-Binary Codes)
  Author: Lin Gui (guileen@gmail.com) — 11 Integer Algebraic Norm Lemmas
  + 31 Conditional Farkas Cut-System Refutations vs. Brouwer's Published Tables
  (8 Ternary + 13 Quaternary + 10 Quinary)
  ===============================================================================

  ZERO Mathlib, ZERO sorryAx, ZERO custom axioms, ZERO Classical.choice.
  Compiled directly with `lean`.

  Scope note:
    Part I proves the integer algebraic norm lemmas over Int.
    Part II checks exact binomial & q-ary Krawtchouk coefficients via `decide`.
    Parts III-V prove that each active linear cut system (`hC1..hC_k`, `hsum`)
    is infeasible (`False`) via `decide` + Farkas multipliers + `omega`.
    The code-to-cut bridge (Poisson subgroup averaging & shortening capacities)
    is proved mathematically in `paper/main.tex` and independently checked
    from basis/DAG metadata by `scripts/verify_all_certs.py`.

  Contents:
    Part I   : Algebraic Norm Obstruction Lemmas (11 Theorems)
                 - Eisenstein Z[zeta_3] norm identity, non-negativity, and
                   3 !| M  ==>  N_{Z[zeta_3]}(S_a) == 1 (mod 3)  /\  N >= 1
                 - Explicit disproof of 3 | M ==> 9 | |S_a|^2 at (2, 1, 0)
                 - Quaternary odd-M parity norm lemma:
                   2 !| S  ==>  S^2 == 1 (mod 4)  /\  S^2 >= 1
                 - Quintic Z[zeta_5] cyclotomic norm mod-5 identity, Galois-orbit
                   AM-GM algebraic identity, exact 1-D orbit bound >= rho_5(M),
                   5 !| M ==> N == 1 (mod 5) /\ orbit sum >= 4, and pointwise
                   counterexample |1 + zeta_5^2|^2 < 1 with orbit sum = 6 >= 4
    Part II  : Exact Binomial & Ternary/Quaternary/Quinary Krawtchouk Polynomials
                 (kernel-checked via `decide`)
    Part III : All 8 Ternary Code Record-Breaking Farkas Refutations
    Part IV  : All 13 Quaternary Code Record-Breaking Farkas Refutations
    Part V   : All 10 Quinary Code Record-Breaking Farkas Refutations
    Part VI  : `#print axioms` Audit for Every Theorem (42 Theorems Total)
-/

namespace QaryFarkasMaster

/-! ## Part I: Algebraic Norm Obstruction Lemmas -/

def eisensteinNorm (n0 n1 n2 : Int) : Int :=
  (n0 - n2) * (n0 - n2) - (n0 - n2) * (n1 - n2) + (n1 - n2) * (n1 - n2)

private theorem sq_sub_int (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  have h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : b * a = a * b := Int.mul_comm b a
  omega

private theorem prod_sub_int (a b c : Int) : (a - c) * (b - c) = a * b - a * c - b * c + c * c := by
  have h1 : (a - c) * (b - c) = a * b - a * c - (c * b - c * c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : c * b = b * c := Int.mul_comm c b
  omega

theorem eisenstein_norm_eq (n0 n1 n2 : Int) :
    eisensteinNorm n0 n1 n2 =
      (n0 + n1 + n2) * (n0 + n1 + n2) - 3 * (n0 * n1 + n1 * n2 + n2 * n0) := by
  unfold eisensteinNorm
  have h1 := sq_sub_int n0 n2
  have h2 := prod_sub_int n0 n1 n2
  have h3 := sq_sub_int n1 n2
  have h4 : (n0 + n1 + n2) * (n0 + n1 + n2) =
      n0 * n0 + n1 * n1 + n2 * n2 + 2 * (n0 * n1) + 2 * (n1 * n2) + 2 * (n2 * n0) := by
    have e1 : (n0 + n1 + n2) * (n0 + n1 + n2) =
        (n0 * n0 + n0 * n1 + n0 * n2) + (n1 * n0 + n1 * n1 + n1 * n2) + (n2 * n0 + n2 * n1 + n2 * n2) := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have c1 : n1 * n0 = n0 * n1 := Int.mul_comm n1 n0
    have c2 : n2 * n1 = n1 * n2 := Int.mul_comm n2 n1
    have c3 : n0 * n2 = n2 * n0 := Int.mul_comm n0 n2
    omega
  have c3 : n0 * n2 = n2 * n0 := Int.mul_comm n0 n2
  omega

theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  if h : 0 <= x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 <= -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hn hn

theorem eisenstein_norm_nonneg (n0 n1 n2 : Int) : 0 <= eisensteinNorm n0 n1 n2 := by
  have h2 : 2 * eisensteinNorm n0 n1 n2 =
      (n0 - n1) * (n0 - n1) + (n1 - n2) * (n1 - n2) + (n2 - n0) * (n2 - n0) := by
    unfold eisensteinNorm
    have a1 := sq_sub_int n0 n2
    have a2 := prod_sub_int n0 n1 n2
    have a3 := sq_sub_int n1 n2
    have b1 := sq_sub_int n0 n1
    have b2 := sq_sub_int n1 n2
    have b3 := sq_sub_int n2 n0
    have c3 : n2 * n0 = n0 * n2 := Int.mul_comm n2 n0
    omega
  have s1 := sq_nonneg_int (n0 - n1)
  have s2 := sq_nonneg_int (n1 - n2)
  have s3 := sq_nonneg_int (n2 - n0)
  omega

private theorem sq_linear_mod (a q r : Int) :
    (a * q + r) * (a * q + r) = a * (a * (q * q) + 2 * (q * r)) + r * r := by
  have h1 : (a * q + r) * (a * q + r) = (a * q) * (a * q) + (a * q) * r + (r * (a * q) + r * r) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h2 : (a * q) * (a * q) = a * (a * (q * q)) := by
    rw [Int.mul_assoc, Int.mul_left_comm q a q, ← Int.mul_assoc]
  have h3 : (a * q) * r = a * (q * r) := Int.mul_assoc a q r
  have h4 : r * (a * q) = a * (q * r) := by rw [Int.mul_comm r (a * q), Int.mul_assoc]
  have h5 : a * (a * (q * q) + 2 * (q * r)) = a * (a * (q * q)) + 2 * (a * (q * r)) := by
    rw [Int.mul_add, Int.mul_left_comm a 2 (q * r)]
  omega

/-- Eisenstein Z[zeta_3] Norm Obstruction: 3 !| M ==> N(S_a) == 1 (mod 3) and N(S_a) >= 1. -/
theorem eisenstein_norm_mod3_and_ge_one (n0 n1 n2 : Int)
    (hndiv : (n0 + n1 + n2) % 3 ≠ 0) :
    eisensteinNorm n0 n1 n2 % 3 = 1 ∧ eisensteinNorm n0 n1 n2 >= 1 := by
  have heq := eisenstein_norm_eq n0 n1 n2
  have hnn := eisenstein_norm_nonneg n0 n1 n2
  have hMmod : (n0 + n1 + n2) % 3 = 1 ∨ (n0 + n1 + n2) % 3 = 2 := by omega
  have hMsq : ((n0 + n1 + n2) * (n0 + n1 + n2)) % 3 = 1 := by
    cases hMmod with
    | inl h1 =>
      have hq : n0 + n1 + n2 = 3 * ((n0 + n1 + n2) / 3) + 1 := by omega
      have hsq : (n0 + n1 + n2) * (n0 + n1 + n2) =
          3 * (3 * (((n0 + n1 + n2) / 3) * ((n0 + n1 + n2) / 3)) + 2 * (((n0 + n1 + n2) / 3) * 1)) + 1 * 1 := by
        conv => lhs; rw [hq]
        exact sq_linear_mod 3 ((n0 + n1 + n2) / 3) 1
      omega
    | inr h2 =>
      have hq : n0 + n1 + n2 = 3 * ((n0 + n1 + n2) / 3) + 2 := by omega
      have hsq : (n0 + n1 + n2) * (n0 + n1 + n2) =
          3 * (3 * (((n0 + n1 + n2) / 3) * ((n0 + n1 + n2) / 3)) + 2 * (((n0 + n1 + n2) / 3) * 2)) + 2 * 2 := by
        conv => lhs; rw [hq]
        exact sq_linear_mod 3 ((n0 + n1 + n2) / 3) 2
      omega
  have hmod : eisensteinNorm n0 n1 n2 % 3 = 1 := by omega
  exact ⟨hmod, by omega⟩

/-- Sharpness boundary when 3 | M: (2, 1, 0) yields N = 3 != 0 (mod 9), refuting 9 | |S_a|^2. -/
theorem eisenstein_mod3_zero_not_div9 :
    (2 + 1 + 0 : Int) % 3 = 0 ∧ eisensteinNorm 2 1 0 = 3 ∧ eisensteinNorm 2 1 0 % 9 ≠ 0 := by
  decide

/-- Quaternary (Z_2^2)^n Odd-M Parity Norm Floor: odd S ==> S^2 == 1 (mod 4) and S^2 >= 1. -/
theorem parity_norm_odd_ge_one (S : Int) (hodd : S % 2 = 1) :
    (S * S) % 4 = 1 ∧ S * S >= 1 := by
  have hnn := sq_nonneg_int S
  have hq : S = 2 * (S / 2) + 1 := by omega
  have hsq : S * S = 2 * (2 * ((S / 2) * (S / 2)) + 2 * ((S / 2) * 1)) + 1 * 1 := by
    conv => lhs; rw [hq]
    exact sq_linear_mod 2 (S / 2) 1
  have h4 : 2 * (2 * ((S / 2) * (S / 2)) + 2 * ((S / 2) * 1)) =
      4 * ((S / 2) * (S / 2) + (S / 2)) := by omega
  have hmod : (S * S) % 4 = 1 := by omega
  exact ⟨hmod, by omega⟩

/-! ### Quintic Z[zeta_5] Cyclotomic Norm & Galois-Orbit AM-GM Lemmas -/

def cyc5A (n0 n1 n2 n3 n4 : Int) : Int :=
  n0 * n0 + n1 * n1 + n2 * n2 + n3 * n3 + n4 * n4

def cyc5B (n0 n1 n2 n3 n4 : Int) : Int :=
  n0 * n1 + n1 * n2 + n2 * n3 + n3 * n4 + n4 * n0

def cyc5C (n0 n1 n2 n3 n4 : Int) : Int :=
  n0 * n2 + n1 * n3 + n2 * n4 + n3 * n0 + n4 * n1

def cyc5Norm (n0 n1 n2 n3 n4 : Int) : Int :=
  (cyc5A n0 n1 n2 n3 n4) * (cyc5A n0 n1 n2 n3 n4)
  - (cyc5A n0 n1 n2 n3 n4) * (cyc5B n0 n1 n2 n3 n4 + cyc5C n0 n1 n2 n3 n4)
  + 3 * ((cyc5B n0 n1 n2 n3 n4) * (cyc5C n0 n1 n2 n3 n4))
  - (cyc5B n0 n1 n2 n3 n4) * (cyc5B n0 n1 n2 n3 n4)
  - (cyc5C n0 n1 n2 n3 n4) * (cyc5C n0 n1 n2 n3 n4)

def cyc5OrbitSum (n0 n1 n2 n3 n4 : Int) : Int :=
  4 * cyc5A n0 n1 n2 n3 n4 - 2 * (cyc5B n0 n1 n2 n3 n4 + cyc5C n0 n1 n2 n3 n4)

private theorem sq_add_int (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  have h1 : (a + b) * (a + b) = (a * a + a * b) + (b * a + b * b) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h2 : b * a = a * b := Int.mul_comm b a
  omega

private theorem cyc5_Msq_eq (n0 n1 n2 n3 n4 : Int) :
    (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) =
      cyc5A n0 n1 n2 n3 n4 + 2 * (cyc5B n0 n1 n2 n3 n4 + cyc5C n0 n1 n2 n3 n4) := by
  unfold cyc5A cyc5B cyc5C
  have h : (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) =
      (n0*n0 + n0*n1 + n0*n2 + n0*n3 + n0*n4) +
      (n1*n0 + n1*n1 + n1*n2 + n1*n3 + n1*n4) +
      (n2*n0 + n2*n1 + n2*n2 + n2*n3 + n2*n4) +
      (n3*n0 + n3*n1 + n3*n2 + n3*n3 + n3*n4) +
      (n4*n0 + n4*n1 + n4*n2 + n4*n3 + n4*n4) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have c01 : n1*n0 = n0*n1 := Int.mul_comm _ _
  have c02 : n2*n0 = n0*n2 := Int.mul_comm _ _
  have c03 : n0*n3 = n3*n0 := Int.mul_comm _ _
  have c04 : n0*n4 = n4*n0 := Int.mul_comm _ _
  have c12 : n2*n1 = n1*n2 := Int.mul_comm _ _
  have c13 : n3*n1 = n1*n3 := Int.mul_comm _ _
  have c14 : n1*n4 = n4*n1 := Int.mul_comm _ _
  have c23 : n3*n2 = n2*n3 := Int.mul_comm _ _
  have c24 : n4*n2 = n2*n4 := Int.mul_comm _ _
  have c34 : n4*n3 = n3*n4 := Int.mul_comm _ _
  omega

/-- Quintic cyclotomic norm modulo 5 identity: N_{Q(zeta_5)/Q}(S_a) == M^4 (mod 5). -/
theorem cyc5_norm_mod5_eq (n0 n1 n2 n3 n4 : Int) :
    let M := n0 + n1 + n2 + n3 + n4
    let B := cyc5B n0 n1 n2 n3 n4
    let C := cyc5C n0 n1 n2 n3 n4
    let T := B + C
    cyc5Norm n0 n1 n2 n3 n4 = (M * M) * (M * M) - 5 * ((M * M) * T) + 5 * (T * T) + 5 * (B * C) := by
  dsimp only [cyc5Norm]
  have hM := cyc5_Msq_eq n0 n1 n2 n3 n4
  generalize cyc5A n0 n1 n2 n3 n4 = A at hM ⊢
  generalize cyc5B n0 n1 n2 n3 n4 = B at hM ⊢
  generalize cyc5C n0 n1 n2 n3 n4 = C at hM ⊢
  generalize (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) = S at hM ⊢
  have hAeq : A = S - 2 * (B + C) := by omega
  rw [hAeq]
  have e1 := sq_sub_int S (2 * (B + C))
  have e2 : S * (2 * (B + C)) = 2 * (S * (B + C)) := by rw [← Int.mul_assoc, Int.mul_comm S 2, Int.mul_assoc]
  have e3 : (2 * (B + C)) * (2 * (B + C)) = 4 * ((B + C) * (B + C)) := by
    have h : (2 * (B + C)) * (2 * (B + C)) = (2 * 2) * ((B + C) * (B + C)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (B + C) 2 (B + C), ← Int.mul_assoc]
    omega
  have e4 : (S - 2 * (B + C)) * (B + C) = S * (B + C) - 2 * ((B + C) * (B + C)) := by
    rw [Int.sub_mul, Int.mul_assoc]
  have e5 := sq_add_int B C
  omega

/-- Algebraic Galois-Orbit AM-GM identity in Z[zeta_5]: (|S_a|^2 + |S_{2a}|^2)^2 = 4*N(S_a) + 5*(B - C)^2. -/
theorem cyc5_galois_amgm_eq (n0 n1 n2 n3 n4 : Int) :
    let A := cyc5A n0 n1 n2 n3 n4
    let B := cyc5B n0 n1 n2 n3 n4
    let C := cyc5C n0 n1 n2 n3 n4
    (2 * A - B - C) * (2 * A - B - C) = 4 * cyc5Norm n0 n1 n2 n3 n4 + 5 * ((B - C) * (B - C)) := by
  dsimp only [cyc5Norm]
  generalize cyc5A n0 n1 n2 n3 n4 = A
  generalize cyc5B n0 n1 n2 n3 n4 = B
  generalize cyc5C n0 n1 n2 n3 n4 = C
  have h1 : 2 * A - B - C = 2 * A - (B + C) := by omega
  rw [h1]
  have e1 := sq_sub_int (2 * A) (B + C)
  have e2 : (2 * A) * (2 * A) = 4 * (A * A) := by
    have h : (2 * A) * (2 * A) = (2 * 2) * (A * A) := by
      rw [Int.mul_assoc, Int.mul_left_comm A 2 A, ← Int.mul_assoc]
    omega
  have e3 : (2 * A) * (B + C) = 2 * (A * (B + C)) := Int.mul_assoc 2 A (B + C)
  have e4 := sq_add_int B C
  have e5 := sq_sub_int B C
  omega

/-- Exact sum-of-squares form of the quintic Galois-orbit sum sum_{c in F_5^x} |S_{ca}|^2. -/
theorem cyc5_orbit_sum_eq_sos (n0 n1 n2 n3 n4 : Int) :
    cyc5OrbitSum n0 n1 n2 n3 n4 =
      (n0 - n1)*(n0 - n1) + (n0 - n2)*(n0 - n2) + (n0 - n3)*(n0 - n3) + (n0 - n4)*(n0 - n4) +
      (n1 - n2)*(n1 - n2) + (n1 - n3)*(n1 - n3) + (n1 - n4)*(n1 - n4) +
      (n2 - n3)*(n2 - n3) + (n2 - n4)*(n2 - n4) + (n3 - n4)*(n3 - n4) := by
  unfold cyc5OrbitSum cyc5A cyc5B cyc5C
  have s01 := sq_sub_int n0 n1; have s02 := sq_sub_int n0 n2
  have s03 := sq_sub_int n0 n3; have s04 := sq_sub_int n0 n4
  have s12 := sq_sub_int n1 n2; have s13 := sq_sub_int n1 n3
  have s14 := sq_sub_int n1 n4; have s23 := sq_sub_int n2 n3
  have s24 := sq_sub_int n2 n4; have s34 := sq_sub_int n3 n4
  have c03 : n0*n3 = n3*n0 := Int.mul_comm _ _
  have c04 : n0*n4 = n4*n0 := Int.mul_comm _ _
  have c14 : n1*n4 = n4*n1 := Int.mul_comm _ _
  omega

/-- Sharp 1-D quintic orbit cell-integrality lower bound: sum_{c in F_5^x} |S_{ca}|^2 >= rho_5(M) = r(5 - r). -/
theorem cyc5_orbit_sum_ge_rho5 (n0 n1 n2 n3 n4 : Int) :
    let M := n0 + n1 + n2 + n3 + n4
    let r := M % 5
    cyc5OrbitSum n0 n1 n2 n3 n4 >= r * (5 - r) := by
  dsimp only []
  have hMsq := cyc5_Msq_eq n0 n1 n2 n3 n4
  have hOrb5 : cyc5OrbitSum n0 n1 n2 n3 n4 = 5 * cyc5A n0 n1 n2 n3 n4 - (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) := by
    unfold cyc5OrbitSum; omega
  have hIntSq : ∀ y : Int, y * y >= y := by
    intro y
    if h : 0 <= y then
      if h0 : y = 0 then rw [h0]; omega
      else
        have h1 : 1 <= y := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left h1 h
        omega
    else
      have hn := sq_nonneg_int y
      omega
  have hMr : n0 + n1 + n2 + n3 + n4 = 5 * ((n0 + n1 + n2 + n3 + n4) / 5) + (n0 + n1 + n2 + n3 + n4) % 5 := by omega
  generalize hq_eq : (n0 + n1 + n2 + n3 + n4) / 5 = q at hMr
  generalize hr_eq : (n0 + n1 + n2 + n3 + n4) % 5 = r at hMr ⊢
  have y0 := hIntSq (n0 - q); have y1 := hIntSq (n1 - q)
  have y2 := hIntSq (n2 - q); have y3 := hIntSq (n3 - q); have y4 := hIntSq (n4 - q)
  have s0 := sq_sub_int n0 q; have s1 := sq_sub_int n1 q
  have s2 := sq_sub_int n2 q; have s3 := sq_sub_int n3 q; have s4 := sq_sub_int n4 q
  have hqM : n0 * q + n1 * q + n2 * q + n3 * q + n4 * q = (n0 + n1 + n2 + n3 + n4) * q := by
    simp only [Int.add_mul]
  have hMq : (n0 + n1 + n2 + n3 + n4) * q = 5 * (q * q) + r * q := by
    rw [hMr, Int.add_mul, Int.mul_assoc]
  have hM2exp : (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) = 25 * (q * q) + 10 * (r * q) + r * r := by
    rw [hMr]
    have a := sq_add_int (5 * q) r
    have b : (5 * q) * (5 * q) = 25 * (q * q) := by
      have h : (5 * q) * (5 * q) = (5 * 5) * (q * q) := by
        rw [Int.mul_assoc, Int.mul_left_comm q 5 q, ← Int.mul_assoc]
      omega
    have c : (5 * q) * r = 5 * (r * q) := by rw [Int.mul_assoc, Int.mul_comm q r]
    omega
  have hr5 : r * (5 - r) = 5 * r - r * r := by rw [Int.mul_sub]; omega
  unfold cyc5A at hOrb5
  omega

/-- Quintic Galois-Orbit Norm Obstruction: 5 !| M ==> N(S_a) == 1 (mod 5) and orbit sum >= 4. -/
theorem cyc5_galois_orbit_ge_four (n0 n1 n2 n3 n4 : Int)
    (hndiv : (n0 + n1 + n2 + n3 + n4) % 5 ≠ 0) :
    cyc5Norm n0 n1 n2 n3 n4 % 5 = 1 ∧
    cyc5OrbitSum n0 n1 n2 n3 n4 >= 4 := by
  have hrho := cyc5_orbit_sum_ge_rho5 n0 n1 n2 n3 n4
  have heq := cyc5_norm_mod5_eq n0 n1 n2 n3 n4
  dsimp only [] at hrho heq
  generalize hM_eq : n0 + n1 + n2 + n3 + n4 = M at hndiv hrho heq
  have hrmod : M % 5 = 1 ∨ M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4 := by omega
  have hOrb4 : cyc5OrbitSum n0 n1 n2 n3 n4 >= 4 := by
    cases hrmod with
    | inl h1 => rw [h1] at hrho; omega
    | inr h234 =>
      cases h234 with
      | inl h2 => rw [h2] at hrho; omega
      | inr h34 =>
        cases h34 with
        | inl h3 => rw [h3] at hrho; omega
        | inr h4 => rw [h4] at hrho; omega
  have hsq_mod : ∀ x : Int, (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := by
    intro x
    have hx : x = 5 * (x / 5) + x % 5 := by omega
    have h1 := sq_add_int (5 * (x / 5)) (x % 5)
    have h2 : (5 * (x / 5)) * (5 * (x / 5)) = 25 * ((x / 5) * (x / 5)) := by
      have h : (5 * (x / 5)) * (5 * (x / 5)) = (5 * 5) * ((x / 5) * (x / 5)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (x / 5) 5 (x / 5), ← Int.mul_assoc]
      omega
    have h3 : (5 * (x / 5)) * (x % 5) = 5 * ((x / 5) * (x % 5)) := Int.mul_assoc 5 (x / 5) (x % 5)
    conv => lhs; rw [hx]
    omega
  have h1 := hsq_mod M
  have h2 := hsq_mod (M * M)
  have hM4mod : ((M * M) * (M * M)) % 5 = 1 := by
    cases hrmod with
    | inl r1 => rw [r1] at h1; rw [h1] at h2; omega
    | inr r234 =>
      cases r234 with
      | inl r2 => rw [r2] at h1; rw [h1] at h2; omega
      | inr r34 =>
        cases r34 with
        | inl r3 => rw [r3] at h1; rw [h1] at h2; omega
        | inr r4 => rw [r4] at h1; rw [h1] at h2; omega
  have hNmod : cyc5Norm n0 n1 n2 n3 n4 % 5 = 1 := by omega
  exact ⟨hNmod, hOrb4⟩

/-- Pointwise counterexample S_a = 1 + zeta_5^2 has |S_a|^2 = (3 - sqrt(5))/2 < 1, yet Galois orbit sum = 6 >= 4. -/
theorem cyc5_pointwise_lt_one_orbit_ge_four :
    (1 + 0 + 1 + 0 + 0 : Int) % 5 ≠ 0 ∧
    (3 - 2 : Int) * (3 - 2) < 5 ∧
    cyc5Norm 1 0 1 0 0 = 1 ∧
    cyc5OrbitSum 1 0 1 0 0 = 6 ∧
    cyc5OrbitSum 1 0 1 0 0 >= 4 := by
  decide

/-! ## Part II: Exact Binomial and q-ary Krawtchouk Polynomials -/

/-- Exact fast binomial coefficient C(n, k) = n(n-1)...(n-k+1) / k!. -/
def choose (n k : Nat) : Nat :=
  if k > n then 0
  else
    let rec go (rem acc : Nat) : Nat :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        let step := k - rem'
        go rem' (acc * (n - step + 1) / step)
    go k 1

/-- Exact q-ary Krawtchouk polynomial K_k^(q)(i) = sum_{j=0}^k (-1)^j (q-1)^(k-j) C(i,j) C(n-i,k-j). -/
def krawtchoukQ (q n k i : Nat) : Int :=
  let rec go (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc + (((q - 1) ^ k : Nat) : Int) * (choose (n - i) k : Int)
    | j' + 1 =>
      let jCur := j' + 1
      let term : Int :=
        if jCur <= i && k >= jCur && k - jCur <= n - i then
          let mag : Int := ((((q - 1) ^ (k - jCur)) * choose i jCur * choose (n - i) (k - jCur) : Nat) : Int)
          if jCur % 2 == 1 then -mag else mag
        else 0
      go j' (acc + term)
  go k 0

def krawtchouk3 (n k i : Nat) : Int := krawtchoukQ 3 n k i
def krawtchouk4 (n k i : Nat) : Int := krawtchoukQ 4 n k i
def krawtchouk5 (n k i : Nat) : Int := krawtchoukQ 5 n k i

private theorem mul_nonpos_of_nonneg_of_nonpos {a b : Int} (ha : 0 <= a) (hb : b <= 0) : a * b <= 0 := by
  have h := Int.mul_le_mul_of_nonneg_left hb ha
  simpa using h


/-! ### Kernel-Verified Krawtchouk Coefficients -/

private theorem k3_9_2_0 : krawtchouk3 9 2 0 = 144 := by decide
private theorem k3_9_2_3 : krawtchouk3 9 2 3 = 27 := by decide
private theorem k3_9_2_4 : krawtchouk3 9 2 4 = 6 := by decide
private theorem k3_9_2_5 : krawtchouk3 9 2 5 = -6 := by decide
private theorem k3_9_2_6 : krawtchouk3 9 2 6 = -9 := by decide
private theorem k3_9_2_7 : krawtchouk3 9 2 7 = -3 := by decide
private theorem k3_9_2_8 : krawtchouk3 9 2 8 = 12 := by decide
private theorem k3_9_2_9 : krawtchouk3 9 2 9 = 36 := by decide
private theorem k3_9_3_0 : krawtchouk3 9 3 0 = 672 := by decide
private theorem k3_9_3_3 : krawtchouk3 9 3 3 = 15 := by decide
private theorem k3_9_3_4 : krawtchouk3 9 3 4 = -24 := by decide
private theorem k3_9_3_5 : krawtchouk3 9 3 5 = -18 := by decide
private theorem k3_9_3_6 : krawtchouk3 9 3 6 = 6 := by decide
private theorem k3_9_3_7 : krawtchouk3 9 3 7 = 21 := by decide
private theorem k3_9_3_8 : krawtchouk3 9 3 8 = 0 := by decide
private theorem k3_9_3_9 : krawtchouk3 9 3 9 = -84 := by decide
private theorem k3_9_4_0 : krawtchouk3 9 4 0 = 2016 := by decide
private theorem k3_9_4_3 : krawtchouk3 9 4 3 = -72 := by decide
private theorem k3_9_4_4 : krawtchouk3 9 4 4 = -39 := by decide
private theorem k3_9_4_5 : krawtchouk3 9 4 5 = 21 := by decide
private theorem k3_9_4_6 : krawtchouk3 9 4 6 = 27 := by decide
private theorem k3_9_4_7 : krawtchouk3 9 4 7 = -21 := by decide
private theorem k3_9_4_8 : krawtchouk3 9 4 8 = -42 := by decide
private theorem k3_9_4_9 : krawtchouk3 9 4 9 = 126 := by decide
private theorem k3_9_5_0 : krawtchouk3 9 5 0 = 4032 := by decide
private theorem k3_9_5_3 : krawtchouk3 9 5 3 = -108 := by decide
private theorem k3_9_5_4 : krawtchouk3 9 5 4 = 42 := by decide
private theorem k3_9_5_5 : krawtchouk3 9 5 5 = 39 := by decide
private theorem k3_9_5_6 : krawtchouk3 9 5 6 = -36 := by decide
private theorem k3_9_5_7 : krawtchouk3 9 5 7 = -21 := by decide
private theorem k3_9_5_8 : krawtchouk3 9 5 8 = 84 := by decide
private theorem k3_9_5_9 : krawtchouk3 9 5 9 = -126 := by decide
private theorem k3_9_8_0 : krawtchouk3 9 8 0 = 2304 := by decide
private theorem k3_9_8_3 : krawtchouk3 9 8 3 = 0 := by decide
private theorem k3_9_8_4 : krawtchouk3 9 8 4 = -48 := by decide
private theorem k3_9_8_5 : krawtchouk3 9 8 5 = 48 := by decide
private theorem k3_9_8_6 : krawtchouk3 9 8 6 = -36 := by decide
private theorem k3_9_8_7 : krawtchouk3 9 8 7 = 24 := by decide
private theorem k3_9_8_8 : krawtchouk3 9 8 8 = -15 := by decide
private theorem k3_9_8_9 : krawtchouk3 9 8 9 = 9 := by decide
private theorem k3_9_9_0 : krawtchouk3 9 9 0 = 512 := by decide
private theorem k3_9_9_3 : krawtchouk3 9 9 3 = -64 := by decide
private theorem k3_9_9_4 : krawtchouk3 9 9 4 = 32 := by decide
private theorem k3_9_9_5 : krawtchouk3 9 9 5 = -16 := by decide
private theorem k3_9_9_6 : krawtchouk3 9 9 6 = 8 := by decide
private theorem k3_9_9_7 : krawtchouk3 9 9 7 = -4 := by decide
private theorem k3_9_9_8 : krawtchouk3 9 9 8 = 2 := by decide
private theorem k3_9_9_9 : krawtchouk3 9 9 9 = -1 := by decide
private theorem k3_10_1_0 : krawtchouk3 10 1 0 = 20 := by decide
private theorem k3_10_1_3 : krawtchouk3 10 1 3 = 11 := by decide
private theorem k3_10_1_4 : krawtchouk3 10 1 4 = 8 := by decide
private theorem k3_10_1_5 : krawtchouk3 10 1 5 = 5 := by decide
private theorem k3_10_1_6 : krawtchouk3 10 1 6 = 2 := by decide
private theorem k3_10_1_7 : krawtchouk3 10 1 7 = -1 := by decide
private theorem k3_10_1_8 : krawtchouk3 10 1 8 = -4 := by decide
private theorem k3_10_1_9 : krawtchouk3 10 1 9 = -7 := by decide
private theorem k3_10_1_10 : krawtchouk3 10 1 10 = -10 := by decide
private theorem k3_10_2_0 : krawtchouk3 10 2 0 = 180 := by decide
private theorem k3_10_2_4 : krawtchouk3 10 2 4 = 18 := by decide
private theorem k3_10_2_5 : krawtchouk3 10 2 5 = 0 := by decide
private theorem k3_10_2_6 : krawtchouk3 10 2 6 = -9 := by decide
private theorem k3_10_2_7 : krawtchouk3 10 2 7 = -9 := by decide
private theorem k3_10_2_8 : krawtchouk3 10 2 8 = 0 := by decide
private theorem k3_10_2_9 : krawtchouk3 10 2 9 = 18 := by decide
private theorem k3_10_2_10 : krawtchouk3 10 2 10 = 45 := by decide
private theorem k3_10_3_0 : krawtchouk3 10 3 0 = 960 := by decide
private theorem k3_10_3_3 : krawtchouk3 10 3 3 = 69 := by decide
private theorem k3_10_3_4 : krawtchouk3 10 3 4 = -12 := by decide
private theorem k3_10_3_5 : krawtchouk3 10 3 5 = -30 := by decide
private theorem k3_10_3_6 : krawtchouk3 10 3 6 = -12 := by decide
private theorem k3_10_3_7 : krawtchouk3 10 3 7 = 15 := by decide
private theorem k3_10_3_8 : krawtchouk3 10 3 8 = 24 := by decide
private theorem k3_10_3_9 : krawtchouk3 10 3 9 = -12 := by decide
private theorem k3_10_3_10 : krawtchouk3 10 3 10 = -120 := by decide
private theorem k3_10_4_0 : krawtchouk3 10 4 0 = 3360 := by decide
private theorem k3_10_4_3 : krawtchouk3 10 4 3 = -42 := by decide
private theorem k3_10_4_4 : krawtchouk3 10 4 4 = -87 := by decide
private theorem k3_10_4_5 : krawtchouk3 10 4 5 = -15 := by decide
private theorem k3_10_4_6 : krawtchouk3 10 4 6 = 39 := by decide
private theorem k3_10_4_7 : krawtchouk3 10 4 7 = 21 := by decide
private theorem k3_10_4_8 : krawtchouk3 10 4 8 = -42 := by decide
private theorem k3_10_4_9 : krawtchouk3 10 4 9 = -42 := by decide
private theorem k3_10_4_10 : krawtchouk3 10 4 10 = 210 := by decide
private theorem k3_10_5_0 : krawtchouk3 10 5 0 = 8064 := by decide
private theorem k3_10_5_3 : krawtchouk3 10 5 3 = -252 := by decide
private theorem k3_10_5_4 : krawtchouk3 10 5 4 = -36 := by decide
private theorem k3_10_5_5 : krawtchouk3 10 5 5 = 81 := by decide
private theorem k3_10_5_6 : krawtchouk3 10 5 6 = 18 := by decide
private theorem k3_10_5_7 : krawtchouk3 10 5 7 = -63 := by decide
private theorem k3_10_5_8 : krawtchouk3 10 5 8 = 0 := by decide
private theorem k3_10_5_9 : krawtchouk3 10 5 9 = 126 := by decide
private theorem k3_10_5_10 : krawtchouk3 10 5 10 = -252 := by decide
private theorem k3_10_6_0 : krawtchouk3 10 6 0 = 13440 := by decide
private theorem k3_10_6_3 : krawtchouk3 10 6 3 = -168 := by decide
private theorem k3_10_6_4 : krawtchouk3 10 6 4 = 156 := by decide
private theorem k3_10_6_5 : krawtchouk3 10 6 5 = 30 := by decide
private theorem k3_10_6_6 : krawtchouk3 10 6 6 = -87 := by decide
private theorem k3_10_6_7 : krawtchouk3 10 6 7 = 21 := by decide
private theorem k3_10_6_8 : krawtchouk3 10 6 8 = 84 := by decide
private theorem k3_10_6_9 : krawtchouk3 10 6 9 = -168 := by decide
private theorem k3_10_6_10 : krawtchouk3 10 6 10 = 210 := by decide
private theorem k3_10_8_0 : krawtchouk3 10 8 0 = 11520 := by decide
private theorem k3_10_8_3 : krawtchouk3 10 8 3 = 288 := by decide
private theorem k3_10_8_4 : krawtchouk3 10 8 4 = -144 := by decide
private theorem k3_10_8_5 : krawtchouk3 10 8 5 = 0 := by decide
private theorem k3_10_8_6 : krawtchouk3 10 8 6 = 72 := by decide
private theorem k3_10_8_7 : krawtchouk3 10 8 7 = -90 := by decide
private theorem k3_10_8_8 : krawtchouk3 10 8 8 = 81 := by decide
private theorem k3_10_8_9 : krawtchouk3 10 8 9 = -63 := by decide
private theorem k3_10_8_10 : krawtchouk3 10 8 10 = 45 := by decide
private theorem k3_10_9_0 : krawtchouk3 10 9 0 = 5120 := by decide
private theorem k3_10_9_3 : krawtchouk3 10 9 3 = -64 := by decide
private theorem k3_10_9_4 : krawtchouk3 10 9 4 = -64 := by decide
private theorem k3_10_9_5 : krawtchouk3 10 9 5 = 80 := by decide
private theorem k3_10_9_6 : krawtchouk3 10 9 6 = -64 := by decide
private theorem k3_10_9_7 : krawtchouk3 10 9 7 = 44 := by decide
private theorem k3_10_9_8 : krawtchouk3 10 9 8 = -28 := by decide
private theorem k3_10_9_9 : krawtchouk3 10 9 9 = 17 := by decide
private theorem k3_10_9_10 : krawtchouk3 10 9 10 = -10 := by decide
private theorem k3_10_10_0 : krawtchouk3 10 10 0 = 1024 := by decide
private theorem k3_10_10_3 : krawtchouk3 10 10 3 = -128 := by decide
private theorem k3_10_10_4 : krawtchouk3 10 10 4 = 64 := by decide
private theorem k3_10_10_5 : krawtchouk3 10 10 5 = -32 := by decide
private theorem k3_10_10_6 : krawtchouk3 10 10 6 = 16 := by decide
private theorem k3_10_10_7 : krawtchouk3 10 10 7 = -8 := by decide
private theorem k3_10_10_8 : krawtchouk3 10 10 8 = 4 := by decide
private theorem k3_10_10_9 : krawtchouk3 10 10 9 = -2 := by decide
private theorem k3_10_10_10 : krawtchouk3 10 10 10 = 1 := by decide
private theorem k3_11_2_0 : krawtchouk3 11 2 0 = 220 := by decide
private theorem k3_11_2_3 : krawtchouk3 11 2 3 = 67 := by decide
private theorem k3_11_2_4 : krawtchouk3 11 2 4 = 34 := by decide
private theorem k3_11_2_5 : krawtchouk3 11 2 5 = 10 := by decide
private theorem k3_11_2_6 : krawtchouk3 11 2 6 = -5 := by decide
private theorem k3_11_2_7 : krawtchouk3 11 2 7 = -11 := by decide
private theorem k3_11_2_8 : krawtchouk3 11 2 8 = -8 := by decide
private theorem k3_11_2_9 : krawtchouk3 11 2 9 = 4 := by decide
private theorem k3_11_2_10 : krawtchouk3 11 2 10 = 25 := by decide
private theorem k3_11_2_11 : krawtchouk3 11 2 11 = 55 := by decide
private theorem k3_11_3_0 : krawtchouk3 11 3 0 = 1320 := by decide
private theorem k3_11_3_3 : krawtchouk3 11 3 3 = 159 := by decide
private theorem k3_11_3_4 : krawtchouk3 11 3 4 = 24 := by decide
private theorem k3_11_3_5 : krawtchouk3 11 3 5 = -30 := by decide
private theorem k3_11_3_6 : krawtchouk3 11 3 6 = -30 := by decide
private theorem k3_11_3_7 : krawtchouk3 11 3 7 = -3 := by decide
private theorem k3_11_3_8 : krawtchouk3 11 3 8 = 24 := by decide
private theorem k3_11_3_9 : krawtchouk3 11 3 9 = 24 := by decide
private theorem k3_11_3_10 : krawtchouk3 11 3 10 = -30 := by decide
private theorem k3_11_3_11 : krawtchouk3 11 3 11 = -165 := by decide
private theorem k3_11_4_0 : krawtchouk3 11 4 0 = 5280 := by decide
private theorem k3_11_4_3 : krawtchouk3 11 4 3 = 96 := by decide
private theorem k3_11_4_4 : krawtchouk3 11 4 4 = -111 := by decide
private theorem k3_11_4_5 : krawtchouk3 11 4 5 = -75 := by decide
private theorem k3_11_4_6 : krawtchouk3 11 4 6 = 15 := by decide
private theorem k3_11_4_7 : krawtchouk3 11 4 7 = 51 := by decide
private theorem k3_11_4_8 : krawtchouk3 11 4 8 = 6 := by decide
private theorem k3_11_4_9 : krawtchouk3 11 4 9 = -66 := by decide
private theorem k3_11_4_10 : krawtchouk3 11 4 10 = -30 := by decide
private theorem k3_11_4_11 : krawtchouk3 11 4 11 = 330 := by decide
private theorem k3_11_5_0 : krawtchouk3 11 5 0 = 14784 := by decide
private theorem k3_11_5_3 : krawtchouk3 11 5 3 = -336 := by decide
private theorem k3_11_5_4 : krawtchouk3 11 5 4 = -210 := by decide
private theorem k3_11_5_5 : krawtchouk3 11 5 5 = 51 := by decide
private theorem k3_11_5_6 : krawtchouk3 11 5 6 = 96 := by decide
private theorem k3_11_5_7 : krawtchouk3 11 5 7 = -21 := by decide
private theorem k3_11_5_8 : krawtchouk3 11 5 8 = -84 := by decide
private theorem k3_11_5_9 : krawtchouk3 11 5 9 = 42 := by decide
private theorem k3_11_5_10 : krawtchouk3 11 5 10 = 168 := by decide
private theorem k3_11_5_11 : krawtchouk3 11 5 11 = -462 := by decide
private theorem k3_11_6_0 : krawtchouk3 11 6 0 = 29568 := by decide
private theorem k3_11_6_3 : krawtchouk3 11 6 3 = -672 := by decide
private theorem k3_11_6_4 : krawtchouk3 11 6 4 = 84 := by decide
private theorem k3_11_6_5 : krawtchouk3 11 6 5 = 192 := by decide
private theorem k3_11_6_6 : krawtchouk3 11 6 6 = -51 := by decide
private theorem k3_11_6_7 : krawtchouk3 11 6 7 = -105 := by decide
private theorem k3_11_6_8 : krawtchouk3 11 6 8 = 84 := by decide
private theorem k3_11_6_9 : krawtchouk3 11 6 9 = 84 := by decide
private theorem k3_11_6_10 : krawtchouk3 11 6 10 = -294 := by decide
private theorem k3_11_6_11 : krawtchouk3 11 6 11 = 462 := by decide
private theorem k3_11_9_0 : krawtchouk3 11 9 0 = 28160 := by decide
private theorem k3_11_9_3 : krawtchouk3 11 9 3 = 512 := by decide
private theorem k3_11_9_4 : krawtchouk3 11 9 4 = -352 := by decide
private theorem k3_11_9_5 : krawtchouk3 11 9 5 = 80 := by decide
private theorem k3_11_9_6 : krawtchouk3 11 9 6 = 80 := by decide
private theorem k3_11_9_7 : krawtchouk3 11 9 7 = -136 := by decide
private theorem k3_11_9_8 : krawtchouk3 11 9 8 = 134 := by decide
private theorem k3_11_9_9 : krawtchouk3 11 9 9 = -109 := by decide
private theorem k3_11_9_10 : krawtchouk3 11 9 10 = 80 := by decide
private theorem k3_11_9_11 : krawtchouk3 11 9 11 = -55 := by decide
private theorem k3_11_10_0 : krawtchouk3 11 10 0 = 11264 := by decide
private theorem k3_11_10_3 : krawtchouk3 11 10 3 = -256 := by decide
private theorem k3_11_10_4 : krawtchouk3 11 10 4 = -64 := by decide
private theorem k3_11_10_5 : krawtchouk3 11 10 5 = 128 := by decide
private theorem k3_11_10_6 : krawtchouk3 11 10 6 = -112 := by decide
private theorem k3_11_10_7 : krawtchouk3 11 10 7 = 80 := by decide
private theorem k3_11_10_8 : krawtchouk3 11 10 8 = -52 := by decide
private theorem k3_11_10_9 : krawtchouk3 11 10 9 = 32 := by decide
private theorem k3_11_10_10 : krawtchouk3 11 10 10 = -19 := by decide
private theorem k3_11_10_11 : krawtchouk3 11 10 11 = 11 := by decide
private theorem k3_11_11_0 : krawtchouk3 11 11 0 = 2048 := by decide
private theorem k3_11_11_3 : krawtchouk3 11 11 3 = -256 := by decide
private theorem k3_11_11_4 : krawtchouk3 11 11 4 = 128 := by decide
private theorem k3_11_11_5 : krawtchouk3 11 11 5 = -64 := by decide
private theorem k3_11_11_6 : krawtchouk3 11 11 6 = 32 := by decide
private theorem k3_11_11_7 : krawtchouk3 11 11 7 = -16 := by decide
private theorem k3_11_11_8 : krawtchouk3 11 11 8 = 8 := by decide
private theorem k3_11_11_9 : krawtchouk3 11 11 9 = -4 := by decide
private theorem k3_11_11_10 : krawtchouk3 11 11 10 = 2 := by decide
private theorem k3_11_11_11 : krawtchouk3 11 11 11 = -1 := by decide
private theorem k3_12_2_0 : krawtchouk3 12 2 0 = 264 := by decide
private theorem k3_12_2_5 : krawtchouk3 12 2 5 = 24 := by decide
private theorem k3_12_2_6 : krawtchouk3 12 2 6 = 3 := by decide
private theorem k3_12_2_7 : krawtchouk3 12 2 7 = -9 := by decide
private theorem k3_12_2_8 : krawtchouk3 12 2 8 = -12 := by decide
private theorem k3_12_2_9 : krawtchouk3 12 2 9 = -6 := by decide
private theorem k3_12_2_10 : krawtchouk3 12 2 10 = 9 := by decide
private theorem k3_12_2_11 : krawtchouk3 12 2 11 = 33 := by decide
private theorem k3_12_2_12 : krawtchouk3 12 2 12 = 66 := by decide
private theorem k3_12_3_0 : krawtchouk3 12 3 0 = 1760 := by decide
private theorem k3_12_3_5 : krawtchouk3 12 3 5 = -10 := by decide
private theorem k3_12_3_6 : krawtchouk3 12 3 6 = -40 := by decide
private theorem k3_12_3_7 : krawtchouk3 12 3 7 = -25 := by decide
private theorem k3_12_3_8 : krawtchouk3 12 3 8 = 8 := by decide
private theorem k3_12_3_9 : krawtchouk3 12 3 9 = 32 := by decide
private theorem k3_12_3_10 : krawtchouk3 12 3 10 = 20 := by decide
private theorem k3_12_3_11 : krawtchouk3 12 3 11 = -55 := by decide
private theorem k3_12_3_12 : krawtchouk3 12 3 12 = -220 := by decide
private theorem k3_12_4_0 : krawtchouk3 12 4 0 = 7920 := by decide
private theorem k3_12_4_5 : krawtchouk3 12 4 5 = -135 := by decide
private theorem k3_12_4_6 : krawtchouk3 12 4 6 = -45 := by decide
private theorem k3_12_4_7 : krawtchouk3 12 4 7 = 45 := by decide
private theorem k3_12_4_8 : krawtchouk3 12 4 8 = 54 := by decide
private theorem k3_12_4_9 : krawtchouk3 12 4 9 = -18 := by decide
private theorem k3_12_4_10 : krawtchouk3 12 4 10 = -90 := by decide
private theorem k3_12_4_11 : krawtchouk3 12 4 11 = 0 := by decide
private theorem k3_12_4_12 : krawtchouk3 12 4 12 = 495 := by decide
private theorem k3_12_5_0 : krawtchouk3 12 5 0 = 25344 := by decide
private theorem k3_12_5_5 : krawtchouk3 12 5 5 = -99 := by decide
private theorem k3_12_5_6 : krawtchouk3 12 5 6 = 126 := by decide
private theorem k3_12_5_7 : krawtchouk3 12 5 7 = 81 := by decide
private theorem k3_12_5_8 : krawtchouk3 12 5 8 = -72 := by decide
private theorem k3_12_5_9 : krawtchouk3 12 5 9 = -90 := by decide
private theorem k3_12_5_10 : krawtchouk3 12 5 10 = 108 := by decide
private theorem k3_12_5_11 : krawtchouk3 12 5 11 = 198 := by decide
private theorem k3_12_5_12 : krawtchouk3 12 5 12 = -792 := by decide
private theorem k3_12_8_0 : krawtchouk3 12 8 0 = 126720 := by decide
private theorem k3_12_8_5 : krawtchouk3 12 8 5 = -360 := by decide
private theorem k3_12_8_6 : krawtchouk3 12 8 6 = -180 := by decide
private theorem k3_12_8_7 : krawtchouk3 12 8 7 = 270 := by decide
private theorem k3_12_8_8 : krawtchouk3 12 8 8 = -63 := by decide
private theorem k3_12_8_9 : krawtchouk3 12 8 9 = -207 := by decide
private theorem k3_12_8_10 : krawtchouk3 12 8 10 = 405 := by decide
private theorem k3_12_8_11 : krawtchouk3 12 8 11 = -495 := by decide
private theorem k3_12_8_12 : krawtchouk3 12 8 12 = 495 := by decide
private theorem k3_12_11_0 : krawtchouk3 12 11 0 = 24576 := by decide
private theorem k3_12_11_5 : krawtchouk3 12 11 5 = 192 := by decide
private theorem k3_12_11_6 : krawtchouk3 12 11 6 = -192 := by decide
private theorem k3_12_11_7 : krawtchouk3 12 11 7 = 144 := by decide
private theorem k3_12_11_8 : krawtchouk3 12 11 8 = -96 := by decide
private theorem k3_12_11_9 : krawtchouk3 12 11 9 = 60 := by decide
private theorem k3_12_11_10 : krawtchouk3 12 11 10 = -36 := by decide
private theorem k3_12_11_11 : krawtchouk3 12 11 11 = 21 := by decide
private theorem k3_12_11_12 : krawtchouk3 12 11 12 = -12 := by decide
private theorem k3_12_12_0 : krawtchouk3 12 12 0 = 4096 := by decide
private theorem k3_12_12_5 : krawtchouk3 12 12 5 = -128 := by decide
private theorem k3_12_12_6 : krawtchouk3 12 12 6 = 64 := by decide
private theorem k3_12_12_7 : krawtchouk3 12 12 7 = -32 := by decide
private theorem k3_12_12_8 : krawtchouk3 12 12 8 = 16 := by decide
private theorem k3_12_12_9 : krawtchouk3 12 12 9 = -8 := by decide
private theorem k3_12_12_10 : krawtchouk3 12 12 10 = 4 := by decide
private theorem k3_12_12_11 : krawtchouk3 12 12 11 = -2 := by decide
private theorem k3_12_12_12 : krawtchouk3 12 12 12 = 1 := by decide
private theorem k3_14_2_0 : krawtchouk3 14 2 0 = 364 := by decide
private theorem k3_14_2_3 : krawtchouk3 14 2 3 = 157 := by decide
private theorem k3_14_2_4 : krawtchouk3 14 2 4 = 106 := by decide
private theorem k3_14_2_5 : krawtchouk3 14 2 5 = 64 := by decide
private theorem k3_14_2_6 : krawtchouk3 14 2 6 = 31 := by decide
private theorem k3_14_2_7 : krawtchouk3 14 2 7 = 7 := by decide
private theorem k3_14_2_8 : krawtchouk3 14 2 8 = -8 := by decide
private theorem k3_14_2_9 : krawtchouk3 14 2 9 = -14 := by decide
private theorem k3_14_2_10 : krawtchouk3 14 2 10 = -11 := by decide
private theorem k3_14_2_11 : krawtchouk3 14 2 11 = 1 := by decide
private theorem k3_14_2_12 : krawtchouk3 14 2 12 = 22 := by decide
private theorem k3_14_2_13 : krawtchouk3 14 2 13 = 52 := by decide
private theorem k3_14_2_14 : krawtchouk3 14 2 14 = 91 := by decide
private theorem k3_14_3_0 : krawtchouk3 14 3 0 = 2912 := by decide
private theorem k3_14_3_3 : krawtchouk3 14 3 3 = 725 := by decide
private theorem k3_14_3_4 : krawtchouk3 14 3 4 = 356 := by decide
private theorem k3_14_3_5 : krawtchouk3 14 3 5 = 122 := by decide
private theorem k3_14_3_6 : krawtchouk3 14 3 6 = -4 := by decide
private theorem k3_14_3_7 : krawtchouk3 14 3 7 = -49 := by decide
private theorem k3_14_3_8 : krawtchouk3 14 3 8 = -40 := by decide
private theorem k3_14_3_9 : krawtchouk3 14 3 9 = -4 := by decide
private theorem k3_14_3_10 : krawtchouk3 14 3 10 = 32 := by decide
private theorem k3_14_3_11 : krawtchouk3 14 3 11 = 41 := by decide
private theorem k3_14_3_12 : krawtchouk3 14 3 12 = -4 := by decide
private theorem k3_14_3_13 : krawtchouk3 14 3 13 = -130 := by decide
private theorem k3_14_3_14 : krawtchouk3 14 3 14 = -364 := by decide
private theorem k3_14_4_0 : krawtchouk3 14 4 0 = 16016 := by decide
private theorem k3_14_4_3 : krawtchouk3 14 4 3 = 1958 := by decide
private theorem k3_14_4_4 : krawtchouk3 14 4 4 = 521 := by decide
private theorem k3_14_4_5 : krawtchouk3 14 4 5 = -79 := by decide
private theorem k3_14_4_6 : krawtchouk3 14 4 6 = -193 := by decide
private theorem k3_14_4_7 : krawtchouk3 14 4 7 = -91 := by decide
private theorem k3_14_4_8 : krawtchouk3 14 4 8 = 38 := by decide
private theorem k3_14_4_9 : krawtchouk3 14 4 9 = 86 := by decide
private theorem k3_14_4_10 : krawtchouk3 14 4 10 = 26 := by decide
private theorem k3_14_4_11 : krawtchouk3 14 4 11 = -88 := by decide
private theorem k3_14_4_12 : krawtchouk3 14 4 12 = -121 := by decide
private theorem k3_14_4_13 : krawtchouk3 14 4 13 = 143 := by decide
private theorem k3_14_4_14 : krawtchouk3 14 4 14 = 1001 := by decide
private theorem k3_14_5_0 : krawtchouk3 14 5 0 = 64064 := by decide
private theorem k3_14_5_3 : krawtchouk3 14 5 3 = 2684 := by decide
private theorem k3_14_5_4 : krawtchouk3 14 5 4 = -316 := by decide
private theorem k3_14_5_5 : krawtchouk3 14 5 5 = -679 := by decide
private theorem k3_14_5_6 : krawtchouk3 14 5 6 = -214 := by decide
private theorem k3_14_5_7 : krawtchouk3 14 5 7 = 161 := by decide
private theorem k3_14_5_8 : krawtchouk3 14 5 8 = 176 := by decide
private theorem k3_14_5_9 : krawtchouk3 14 5 9 = -34 := by decide
private theorem k3_14_5_10 : krawtchouk3 14 5 10 = -172 := by decide
private theorem k3_14_5_11 : krawtchouk3 14 5 11 = -22 := by decide
private theorem k3_14_5_12 : krawtchouk3 14 5 12 = 308 := by decide
private theorem k3_14_5_13 : krawtchouk3 14 5 13 = 143 := by decide
private theorem k3_14_5_14 : krawtchouk3 14 5 14 = -2002 := by decide
private theorem k3_14_6_0 : krawtchouk3 14 6 0 = 192192 := by decide
private theorem k3_14_6_3 : krawtchouk3 14 6 3 = -264 := by decide
private theorem k3_14_6_4 : krawtchouk3 14 6 4 = -2316 := by decide
private theorem k3_14_6_5 : krawtchouk3 14 6 5 = -642 := by decide
private theorem k3_14_6_6 : krawtchouk3 14 6 6 = 465 := by decide
private theorem k3_14_6_7 : krawtchouk3 14 6 7 = 357 := by decide
private theorem k3_14_6_8 : krawtchouk3 14 6 8 = -156 := by decide
private theorem k3_14_6_9 : krawtchouk3 14 6 9 = -264 := by decide
private theorem k3_14_6_10 : krawtchouk3 14 6 10 = 114 := by decide
private theorem k3_14_6_11 : krawtchouk3 14 6 11 = 330 := by decide
private theorem k3_14_6_12 : krawtchouk3 14 6 12 = -264 := by decide
private theorem k3_14_6_13 : krawtchouk3 14 6 13 = -858 := by decide
private theorem k3_14_6_14 : krawtchouk3 14 6 14 = 3003 := by decide
private theorem k3_14_7_0 : krawtchouk3 14 7 0 = 439296 := by decide
private theorem k3_14_7_3 : krawtchouk3 14 7 3 = -7392 := by decide
private theorem k3_14_7_4 : krawtchouk3 14 7 4 = -2496 := by decide
private theorem k3_14_7_5 : krawtchouk3 14 7 5 = 1104 := by decide
private theorem k3_14_7_6 : krawtchouk3 14 7 6 = 816 := by decide
private theorem k3_14_7_7 : krawtchouk3 14 7 7 = -363 := by decide
private theorem k3_14_7_8 : krawtchouk3 14 7 8 = -408 := by decide
private theorem k3_14_7_9 : krawtchouk3 14 7 9 = 276 := by decide
private theorem k3_14_7_10 : krawtchouk3 14 7 10 = 312 := by decide
private theorem k3_14_7_11 : krawtchouk3 14 7 11 = -462 := by decide
private theorem k3_14_7_12 : krawtchouk3 14 7 12 = -264 := by decide
private theorem k3_14_7_13 : krawtchouk3 14 7 13 = 1716 := by decide
private theorem k3_14_7_14 : krawtchouk3 14 7 14 = -3432 := by decide
private theorem k3_14_8_0 : krawtchouk3 14 8 0 = 768768 := by decide
private theorem k3_14_8_3 : krawtchouk3 14 8 3 = -10560 := by decide
private theorem k3_14_8_4 : krawtchouk3 14 8 4 = 1824 := by decide
private theorem k3_14_8_5 : krawtchouk3 14 8 5 = 2112 := by decide
private theorem k3_14_8_6 : krawtchouk3 14 8 6 = -624 := by decide
private theorem k3_14_8_7 : krawtchouk3 14 8 7 = -714 := by decide
private theorem k3_14_8_8 : krawtchouk3 14 8 8 = 465 := by decide
private theorem k3_14_8_9 : krawtchouk3 14 8 9 = 321 := by decide
private theorem k3_14_8_10 : krawtchouk3 14 8 10 = -579 := by decide
private theorem k3_14_8_11 : krawtchouk3 14 8 11 = 33 := by decide
private theorem k3_14_8_12 : krawtchouk3 14 8 12 = 1023 := by decide
private theorem k3_14_8_13 : krawtchouk3 14 8 13 = -2145 := by decide
private theorem k3_14_8_14 : krawtchouk3 14 8 14 = 3003 := by decide
private theorem k3_14_11_0 : krawtchouk3 14 11 0 = 745472 := by decide
private theorem k3_14_11_3 : krawtchouk3 14 11 3 = 10496 := by decide
private theorem k3_14_11_4 : krawtchouk3 14 11 4 = -4096 := by decide
private theorem k3_14_11_5 : krawtchouk3 14 11 5 = -256 := by decide
private theorem k3_14_11_6 : krawtchouk3 14 11 6 = 1280 := by decide
private theorem k3_14_11_7 : krawtchouk3 14 11 7 = -784 := by decide
private theorem k3_14_11_8 : krawtchouk3 14 11 8 = 32 := by decide
private theorem k3_14_11_9 : krawtchouk3 14 11 9 = 488 := by decide
private theorem k3_14_11_10 : krawtchouk3 14 11 10 = -712 := by decide
private theorem k3_14_11_11 : krawtchouk3 14 11 11 = 725 := by decide
private theorem k3_14_11_12 : krawtchouk3 14 11 12 = -628 := by decide
private theorem k3_14_11_13 : krawtchouk3 14 11 13 = 494 := by decide
private theorem k3_14_11_14 : krawtchouk3 14 11 14 = -364 := by decide
private theorem k3_14_12_0 : krawtchouk3 14 12 0 = 372736 := by decide
private theorem k3_14_12_3 : krawtchouk3 14 12 3 = -512 := by decide
private theorem k3_14_12_4 : krawtchouk3 14 12 4 = -2816 := by decide
private theorem k3_14_12_5 : krawtchouk3 14 12 5 = 1792 := by decide
private theorem k3_14_12_6 : krawtchouk3 14 12 6 = -512 := by decide
private theorem k3_14_12_7 : krawtchouk3 14 12 7 = -224 := by decide
private theorem k3_14_12_8 : krawtchouk3 14 12 8 = 496 := by decide
private theorem k3_14_12_9 : krawtchouk3 14 12 9 = -512 := by decide
private theorem k3_14_12_10 : krawtchouk3 14 12 10 = 424 := by decide
private theorem k3_14_12_11 : krawtchouk3 14 12 11 = -314 := by decide
private theorem k3_14_12_12 : krawtchouk3 14 12 12 = 217 := by decide
private theorem k3_14_12_13 : krawtchouk3 14 12 13 = -143 := by decide
private theorem k3_14_12_14 : krawtchouk3 14 12 14 = 91 := by decide
private theorem k3_14_13_0 : krawtchouk3 14 13 0 = 114688 := by decide
private theorem k3_14_13_3 : krawtchouk3 14 13 3 = -5120 := by decide
private theorem k3_14_13_4 : krawtchouk3 14 13 4 = 1024 := by decide
private theorem k3_14_13_5 : krawtchouk3 14 13 5 = 256 := by decide
private theorem k3_14_13_6 : krawtchouk3 14 13 6 = -512 := by decide
private theorem k3_14_13_7 : krawtchouk3 14 13 7 = 448 := by decide
private theorem k3_14_13_8 : krawtchouk3 14 13 8 = -320 := by decide
private theorem k3_14_13_9 : krawtchouk3 14 13 9 = 208 := by decide
private theorem k3_14_13_10 : krawtchouk3 14 13 10 = -128 := by decide
private theorem k3_14_13_11 : krawtchouk3 14 13 11 = 76 := by decide
private theorem k3_14_13_12 : krawtchouk3 14 13 12 = -44 := by decide
private theorem k3_14_13_13 : krawtchouk3 14 13 13 = 25 := by decide
private theorem k3_14_13_14 : krawtchouk3 14 13 14 = -14 := by decide
private theorem k3_14_14_0 : krawtchouk3 14 14 0 = 16384 := by decide
private theorem k3_14_14_3 : krawtchouk3 14 14 3 = -2048 := by decide
private theorem k3_14_14_4 : krawtchouk3 14 14 4 = 1024 := by decide
private theorem k3_14_14_5 : krawtchouk3 14 14 5 = -512 := by decide
private theorem k3_14_14_6 : krawtchouk3 14 14 6 = 256 := by decide
private theorem k3_14_14_7 : krawtchouk3 14 14 7 = -128 := by decide
private theorem k3_14_14_8 : krawtchouk3 14 14 8 = 64 := by decide
private theorem k3_14_14_9 : krawtchouk3 14 14 9 = -32 := by decide
private theorem k3_14_14_10 : krawtchouk3 14 14 10 = 16 := by decide
private theorem k3_14_14_11 : krawtchouk3 14 14 11 = -8 := by decide
private theorem k3_14_14_12 : krawtchouk3 14 14 12 = 4 := by decide
private theorem k3_14_14_13 : krawtchouk3 14 14 13 = -2 := by decide
private theorem k3_14_14_14 : krawtchouk3 14 14 14 = 1 := by decide
private theorem k3_15_2_0 : krawtchouk3 15 2 0 = 420 := by decide
private theorem k3_15_2_3 : krawtchouk3 15 2 3 = 195 := by decide
private theorem k3_15_2_4 : krawtchouk3 15 2 4 = 138 := by decide
private theorem k3_15_2_5 : krawtchouk3 15 2 5 = 90 := by decide
private theorem k3_15_2_6 : krawtchouk3 15 2 6 = 51 := by decide
private theorem k3_15_2_7 : krawtchouk3 15 2 7 = 21 := by decide
private theorem k3_15_2_8 : krawtchouk3 15 2 8 = 0 := by decide
private theorem k3_15_2_9 : krawtchouk3 15 2 9 = -12 := by decide
private theorem k3_15_2_10 : krawtchouk3 15 2 10 = -15 := by decide
private theorem k3_15_2_11 : krawtchouk3 15 2 11 = -9 := by decide
private theorem k3_15_2_12 : krawtchouk3 15 2 12 = 6 := by decide
private theorem k3_15_2_13 : krawtchouk3 15 2 13 = 30 := by decide
private theorem k3_15_2_14 : krawtchouk3 15 2 14 = 63 := by decide
private theorem k3_15_2_15 : krawtchouk3 15 2 15 = 105 := by decide
private theorem k3_15_3_0 : krawtchouk3 15 3 0 = 3640 := by decide
private theorem k3_15_3_3 : krawtchouk3 15 3 3 = 1039 := by decide
private theorem k3_15_3_4 : krawtchouk3 15 3 4 = 568 := by decide
private theorem k3_15_3_5 : krawtchouk3 15 3 5 = 250 := by decide
private theorem k3_15_3_6 : krawtchouk3 15 3 6 = 58 := by decide
private theorem k3_15_3_7 : krawtchouk3 15 3 7 = -35 := by decide
private theorem k3_15_3_8 : krawtchouk3 15 3 8 = -56 := by decide
private theorem k3_15_3_9 : krawtchouk3 15 3 9 = -32 := by decide
private theorem k3_15_3_10 : krawtchouk3 15 3 10 = 10 := by decide
private theorem k3_15_3_11 : krawtchouk3 15 3 11 = 43 := by decide
private theorem k3_15_3_12 : krawtchouk3 15 3 12 = 40 := by decide
private theorem k3_15_3_13 : krawtchouk3 15 3 13 = -26 := by decide
private theorem k3_15_3_14 : krawtchouk3 15 3 14 = -182 := by decide
private theorem k3_15_3_15 : krawtchouk3 15 3 15 = -455 := by decide
private theorem k3_15_4_0 : krawtchouk3 15 4 0 = 21840 := by decide
private theorem k3_15_4_3 : krawtchouk3 15 4 3 = 3408 := by decide
private theorem k3_15_4_4 : krawtchouk3 15 4 4 = 1233 := by decide
private theorem k3_15_4_5 : krawtchouk3 15 4 5 = 165 := by decide
private theorem k3_15_4_6 : krawtchouk3 15 4 6 = -201 := by decide
private theorem k3_15_4_7 : krawtchouk3 15 4 7 = -189 := by decide
private theorem k3_15_4_8 : krawtchouk3 15 4 8 = -42 := by decide
private theorem k3_15_4_9 : krawtchouk3 15 4 9 = 78 := by decide
private theorem k3_15_4_10 : krawtchouk3 15 4 10 = 90 := by decide
private theorem k3_15_4_11 : krawtchouk3 15 4 11 = -6 := by decide
private theorem k3_15_4_12 : krawtchouk3 15 4 12 = -129 := by decide
private theorem k3_15_4_13 : krawtchouk3 15 4 13 = -117 := by decide
private theorem k3_15_4_14 : krawtchouk3 15 4 14 = 273 := by decide
private theorem k3_15_4_15 : krawtchouk3 15 4 15 = 1365 := by decide
private theorem k3_15_5_0 : krawtchouk3 15 5 0 = 96096 := by decide
private theorem k3_15_5_3 : krawtchouk3 15 5 3 = 6600 := by decide
private theorem k3_15_5_4 : krawtchouk3 15 5 4 = 726 := by decide
private theorem k3_15_5_5 : krawtchouk3 15 5 5 = -837 := by decide
private theorem k3_15_5_6 : krawtchouk3 15 5 6 = -600 := by decide
private theorem k3_15_5_7 : krawtchouk3 15 5 7 = -21 := by decide
private theorem k3_15_5_8 : krawtchouk3 15 5 8 = 252 := by decide
private theorem k3_15_5_9 : krawtchouk3 15 5 9 = 138 := by decide
private theorem k3_15_5_10 : krawtchouk3 15 5 10 = -120 := by decide
private theorem k3_15_5_11 : krawtchouk3 15 5 11 = -198 := by decide
private theorem k3_15_5_12 : krawtchouk3 15 5 12 = 66 := by decide
private theorem k3_15_5_13 : krawtchouk3 15 5 13 = 429 := by decide
private theorem k3_15_5_14 : krawtchouk3 15 5 14 = 0 := by decide
private theorem k3_15_5_15 : krawtchouk3 15 5 15 = -3003 := by decide
private theorem k3_15_6_0 : krawtchouk3 15 6 0 = 320320 := by decide
private theorem k3_15_6_3 : krawtchouk3 15 6 3 = 5104 := by decide
private theorem k3_15_6_4 : krawtchouk3 15 6 4 = -2948 := by decide
private theorem k3_15_6_5 : krawtchouk3 15 6 5 = -2000 := by decide
private theorem k3_15_6_6 : krawtchouk3 15 6 6 = 37 := by decide
private theorem k3_15_6_7 : krawtchouk3 15 6 7 = 679 := by decide
private theorem k3_15_6_8 : krawtchouk3 15 6 8 = 196 := by decide
private theorem k3_15_6_9 : krawtchouk3 15 6 9 = -332 := by decide
private theorem k3_15_6_10 : krawtchouk3 15 6 10 = -230 := by decide
private theorem k3_15_6_11 : krawtchouk3 15 6 11 = 286 := by decide
private theorem k3_15_6_12 : krawtchouk3 15 6 12 = 352 := by decide
private theorem k3_15_6_13 : krawtchouk3 15 6 13 = -572 := by decide
private theorem k3_15_6_14 : krawtchouk3 15 6 14 = -1001 := by decide
private theorem k3_15_6_15 : krawtchouk3 15 6 15 = 5005 := by decide
private theorem k3_15_7_0 : krawtchouk3 15 7 0 = 823680 := by decide
private theorem k3_15_7_3 : krawtchouk3 15 7 3 = -7920 := by decide
private theorem k3_15_7_4 : krawtchouk3 15 7 4 = -7128 := by decide
private theorem k3_15_7_5 : krawtchouk3 15 7 5 = -180 := by decide
private theorem k3_15_7_6 : krawtchouk3 15 7 6 = 1746 := by decide
private theorem k3_15_7_7 : krawtchouk3 15 7 7 = 351 := by decide
private theorem k3_15_7_8 : krawtchouk3 15 7 8 = -720 := by decide
private theorem k3_15_7_9 : krawtchouk3 15 7 9 = -252 := by decide
private theorem k3_15_7_10 : krawtchouk3 15 7 10 = 540 := by decide
private theorem k3_15_7_11 : krawtchouk3 15 7 11 = 198 := by decide
private theorem k3_15_7_12 : krawtchouk3 15 7 12 = -792 := by decide
private theorem k3_15_7_13 : krawtchouk3 15 7 13 = 0 := by decide
private theorem k3_15_7_14 : krawtchouk3 15 7 14 = 2574 := by decide
private theorem k3_15_7_15 : krawtchouk3 15 7 15 = -6435 := by decide
private theorem k3_15_8_0 : krawtchouk3 15 8 0 = 1647360 := by decide
private theorem k3_15_8_3 : krawtchouk3 15 8 3 = -25344 := by decide
private theorem k3_15_8_4 : krawtchouk3 15 8 4 = -3168 := by decide
private theorem k3_15_8_5 : krawtchouk3 15 8 5 = 4320 := by decide
private theorem k3_15_8_6 : krawtchouk3 15 8 6 = 1008 := by decide
private theorem k3_15_8_7 : krawtchouk3 15 8 7 = -1440 := by decide
private theorem k3_15_8_8 : krawtchouk3 15 8 8 = -351 := by decide
private theorem k3_15_8_9 : krawtchouk3 15 8 9 = 873 := by decide
private theorem k3_15_8_10 : krawtchouk3 15 8 10 = 45 := by decide
private theorem k3_15_8_11 : krawtchouk3 15 8 11 = -891 := by decide
private theorem k3_15_8_12 : krawtchouk3 15 8 12 = 495 := by decide
private theorem k3_15_8_13 : krawtchouk3 15 8 13 = 1287 := by decide
private theorem k3_15_8_14 : krawtchouk3 15 8 14 = -3861 := by decide
private theorem k3_15_8_15 : krawtchouk3 15 8 15 = 6435 := by decide
private theorem k3_15_9_0 : krawtchouk3 15 9 0 = 2562560 := by decide
private theorem k3_15_9_3 : krawtchouk3 15 9 3 = -22528 := by decide
private theorem k3_15_9_4 : krawtchouk3 15 9 4 = 9152 := by decide
private theorem k3_15_9_5 : krawtchouk3 15 9 5 = 3680 := by decide
private theorem k3_15_9_6 : krawtchouk3 15 9 6 = -2656 := by decide
private theorem k3_15_9_7 : krawtchouk3 15 9 7 = -784 := by decide
private theorem k3_15_9_8 : krawtchouk3 15 9 8 = 1358 := by decide
private theorem k3_15_9_9 : krawtchouk3 15 9 9 = -37 := by decide
private theorem k3_15_9_10 : krawtchouk3 15 9 10 = -1000 := by decide
private theorem k3_15_9_11 : krawtchouk3 15 9 11 = 737 := by decide
private theorem k3_15_9_12 : krawtchouk3 15 9 12 = 638 := by decide
private theorem k3_15_9_13 : krawtchouk3 15 9 13 = -2431 := by decide
private theorem k3_15_9_14 : krawtchouk3 15 9 14 = 4004 := by decide
private theorem k3_15_9_15 : krawtchouk3 15 9 15 = -5005 := by decide
private theorem k3_15_12_0 : krawtchouk3 15 12 0 = 1863680 := by decide
private theorem k3_15_12_3 : krawtchouk3 15 12 3 = 20480 := by decide
private theorem k3_15_12_4 : krawtchouk3 15 12 4 = -11008 := by decide
private theorem k3_15_12_5 : krawtchouk3 15 12 5 = 1280 := by decide
private theorem k3_15_12_6 : krawtchouk3 15 12 6 = 2048 := by decide
private theorem k3_15_12_7 : krawtchouk3 15 12 7 = -1792 := by decide
private theorem k3_15_12_8 : krawtchouk3 15 12 8 = 560 := by decide
private theorem k3_15_12_9 : krawtchouk3 15 12 9 = 464 := by decide
private theorem k3_15_12_10 : krawtchouk3 15 12 10 = -1000 := by decide
private theorem k3_15_12_11 : krawtchouk3 15 12 11 = 1136 := by decide
private theorem k3_15_12_12 : krawtchouk3 15 12 12 = -1039 := by decide
private theorem k3_15_12_13 : krawtchouk3 15 12 13 = 845 := by decide
private theorem k3_15_12_14 : krawtchouk3 15 12 14 = -637 := by decide
private theorem k3_15_12_15 : krawtchouk3 15 12 15 = 455 := by decide
private theorem k3_15_13_0 : krawtchouk3 15 13 0 = 860160 := by decide
private theorem k3_15_13_3 : krawtchouk3 15 13 3 = -6144 := by decide
private theorem k3_15_13_4 : krawtchouk3 15 13 4 = -4608 := by decide
private theorem k3_15_13_5 : krawtchouk3 15 13 5 = 3840 := by decide
private theorem k3_15_13_6 : krawtchouk3 15 13 6 = -1536 := by decide
private theorem k3_15_13_7 : krawtchouk3 15 13 7 = 0 := by decide
private theorem k3_15_13_8 : krawtchouk3 15 13 8 = 672 := by decide
private theorem k3_15_13_9 : krawtchouk3 15 13 9 = -816 := by decide
private theorem k3_15_13_10 : krawtchouk3 15 13 10 = 720 := by decide
private theorem k3_15_13_11 : krawtchouk3 15 13 11 = -552 := by decide
private theorem k3_15_13_12 : krawtchouk3 15 13 12 = 390 := by decide
private theorem k3_15_13_13 : krawtchouk3 15 13 13 = -261 := by decide
private theorem k3_15_13_14 : krawtchouk3 15 13 14 = 168 := by decide
private theorem k3_15_13_15 : krawtchouk3 15 13 15 = -105 := by decide
private theorem k3_15_14_0 : krawtchouk3 15 14 0 = 245760 := by decide
private theorem k3_15_14_3 : krawtchouk3 15 14 3 = -12288 := by decide
private theorem k3_15_14_4 : krawtchouk3 15 14 4 = 3072 := by decide
private theorem k3_15_14_5 : krawtchouk3 15 14 5 = 0 := by decide
private theorem k3_15_14_6 : krawtchouk3 15 14 6 = -768 := by decide
private theorem k3_15_14_7 : krawtchouk3 15 14 7 = 768 := by decide
private theorem k3_15_14_8 : krawtchouk3 15 14 8 = -576 := by decide
private theorem k3_15_14_9 : krawtchouk3 15 14 9 = 384 := by decide
private theorem k3_15_14_10 : krawtchouk3 15 14 10 = -240 := by decide
private theorem k3_15_14_11 : krawtchouk3 15 14 11 = 144 := by decide
private theorem k3_15_14_12 : krawtchouk3 15 14 12 = -84 := by decide
private theorem k3_15_14_13 : krawtchouk3 15 14 13 = 48 := by decide
private theorem k3_15_14_14 : krawtchouk3 15 14 14 = -27 := by decide
private theorem k3_15_14_15 : krawtchouk3 15 14 15 = 15 := by decide
private theorem k3_15_15_0 : krawtchouk3 15 15 0 = 32768 := by decide
private theorem k3_15_15_3 : krawtchouk3 15 15 3 = -4096 := by decide
private theorem k3_15_15_4 : krawtchouk3 15 15 4 = 2048 := by decide
private theorem k3_15_15_5 : krawtchouk3 15 15 5 = -1024 := by decide
private theorem k3_15_15_6 : krawtchouk3 15 15 6 = 512 := by decide
private theorem k3_15_15_7 : krawtchouk3 15 15 7 = -256 := by decide
private theorem k3_15_15_8 : krawtchouk3 15 15 8 = 128 := by decide
private theorem k3_15_15_9 : krawtchouk3 15 15 9 = -64 := by decide
private theorem k3_15_15_10 : krawtchouk3 15 15 10 = 32 := by decide
private theorem k3_15_15_11 : krawtchouk3 15 15 11 = -16 := by decide
private theorem k3_15_15_12 : krawtchouk3 15 15 12 = 8 := by decide
private theorem k3_15_15_13 : krawtchouk3 15 15 13 = -4 := by decide
private theorem k3_15_15_14 : krawtchouk3 15 15 14 = 2 := by decide
private theorem k3_15_15_15 : krawtchouk3 15 15 15 = -1 := by decide
private theorem k3_16_2_0 : krawtchouk3 16 2 0 = 480 := by decide
private theorem k3_16_2_5 : krawtchouk3 16 2 5 = 120 := by decide
private theorem k3_16_2_6 : krawtchouk3 16 2 6 = 75 := by decide
private theorem k3_16_2_7 : krawtchouk3 16 2 7 = 39 := by decide
private theorem k3_16_2_8 : krawtchouk3 16 2 8 = 12 := by decide
private theorem k3_16_2_9 : krawtchouk3 16 2 9 = -6 := by decide
private theorem k3_16_2_10 : krawtchouk3 16 2 10 = -15 := by decide
private theorem k3_16_2_11 : krawtchouk3 16 2 11 = -15 := by decide
private theorem k3_16_2_12 : krawtchouk3 16 2 12 = -6 := by decide
private theorem k3_16_2_13 : krawtchouk3 16 2 13 = 12 := by decide
private theorem k3_16_2_14 : krawtchouk3 16 2 14 = 39 := by decide
private theorem k3_16_2_15 : krawtchouk3 16 2 15 = 75 := by decide
private theorem k3_16_2_16 : krawtchouk3 16 2 16 = 120 := by decide
private theorem k3_16_3_0 : krawtchouk3 16 3 0 = 4480 := by decide
private theorem k3_16_3_5 : krawtchouk3 16 3 5 = 430 := by decide
private theorem k3_16_3_6 : krawtchouk3 16 3 6 = 160 := by decide
private theorem k3_16_3_7 : krawtchouk3 16 3 7 = 7 := by decide
private theorem k3_16_3_8 : krawtchouk3 16 3 8 = -56 := by decide
private theorem k3_16_3_9 : krawtchouk3 16 3 9 = -56 := by decide
private theorem k3_16_3_10 : krawtchouk3 16 3 10 = -20 := by decide
private theorem k3_16_3_11 : krawtchouk3 16 3 11 = 25 := by decide
private theorem k3_16_3_12 : krawtchouk3 16 3 12 = 52 := by decide
private theorem k3_16_3_13 : krawtchouk3 16 3 13 = 34 := by decide
private theorem k3_16_3_14 : krawtchouk3 16 3 14 = -56 := by decide
private theorem k3_16_3_15 : krawtchouk3 16 3 15 = -245 := by decide
private theorem k3_16_3_16 : krawtchouk3 16 3 16 = -560 := by decide
private theorem k3_16_4_0 : krawtchouk3 16 4 0 = 29120 := by decide
private theorem k3_16_4_5 : krawtchouk3 16 4 5 = 665 := by decide
private theorem k3_16_4_6 : krawtchouk3 16 4 6 = -85 := by decide
private theorem k3_16_4_7 : krawtchouk3 16 4 7 = -259 := by decide
private theorem k3_16_4_8 : krawtchouk3 16 4 8 = -154 := by decide
private theorem k3_16_4_9 : krawtchouk3 16 4 9 = 14 := by decide
private theorem k3_16_4_10 : krawtchouk3 16 4 10 = 110 := by decide
private theorem k3_16_4_11 : krawtchouk3 16 4 11 = 80 := by decide
private theorem k3_16_4_12 : krawtchouk3 16 4 12 = -49 := by decide
private theorem k3_16_4_13 : krawtchouk3 16 4 13 = -169 := by decide
private theorem k3_16_4_14 : krawtchouk3 16 4 14 = -91 := by decide
private theorem k3_16_4_15 : krawtchouk3 16 4 15 = 455 := by decide
private theorem k3_16_4_16 : krawtchouk3 16 4 16 = 1820 := by decide
private theorem k3_16_5_0 : krawtchouk3 16 5 0 = 139776 := by decide
private theorem k3_16_5_5 : krawtchouk3 16 5 5 = -507 := by decide
private theorem k3_16_5_6 : krawtchouk3 16 5 6 = -1002 := by decide
private theorem k3_16_5_7 : krawtchouk3 16 5 7 = -399 := by decide
private theorem k3_16_5_8 : krawtchouk3 16 5 8 = 168 := by decide
private theorem k3_16_5_9 : krawtchouk3 16 5 9 = 294 := by decide
private theorem k3_16_5_10 : krawtchouk3 16 5 10 = 60 := by decide
private theorem k3_16_5_11 : krawtchouk3 16 5 11 = -210 := by decide
private theorem k3_16_5_12 : krawtchouk3 16 5 12 = -192 := by decide
private theorem k3_16_5_13 : krawtchouk3 16 5 13 = 195 := by decide
private theorem k3_16_5_14 : krawtchouk3 16 5 14 = 546 := by decide
private theorem k3_16_5_15 : krawtchouk3 16 5 15 = -273 := by decide
private theorem k3_16_5_16 : krawtchouk3 16 5 16 = -4368 := by decide
private theorem k3_16_6_0 : krawtchouk3 16 6 0 = 512512 := by decide
private theorem k3_16_6_5 : krawtchouk3 16 6 5 = -3674 := by decide
private theorem k3_16_6_6 : krawtchouk3 16 6 6 = -1163 := by decide
private theorem k3_16_6_7 : krawtchouk3 16 6 7 = 637 := by decide
private theorem k3_16_6_8 : krawtchouk3 16 6 8 = 700 := by decide
private theorem k3_16_6_9 : krawtchouk3 16 6 9 = -56 := by decide
private theorem k3_16_6_10 : krawtchouk3 16 6 10 = -470 := by decide
private theorem k3_16_6_11 : krawtchouk3 16 6 11 = -110 := by decide
private theorem k3_16_6_12 : krawtchouk3 16 6 12 = 484 := by decide
private theorem k3_16_6_13 : krawtchouk3 16 6 13 = 286 := by decide
private theorem k3_16_6_14 : krawtchouk3 16 6 14 = -1001 := by decide
private theorem k3_16_6_15 : krawtchouk3 16 6 15 = -1001 := by decide
private theorem k3_16_6_16 : krawtchouk3 16 6 16 = 8008 := by decide
private theorem k3_16_7_0 : krawtchouk3 16 7 0 = 1464320 := by decide
private theorem k3_16_7_5 : krawtchouk3 16 7 5 = -4180 := by decide
private theorem k3_16_7_6 : krawtchouk3 16 7 6 = 1820 := by decide
private theorem k3_16_7_7 : krawtchouk3 16 7 7 = 1709 := by decide
private theorem k3_16_7_8 : krawtchouk3 16 7 8 = -328 := by decide
private theorem k3_16_7_9 : krawtchouk3 16 7 9 = -916 := by decide
private theorem k3_16_7_10 : krawtchouk3 16 7 10 = 80 := by decide
private theorem k3_16_7_11 : krawtchouk3 16 7 11 = 770 := by decide
private theorem k3_16_7_12 : krawtchouk3 16 7 12 = -88 := by decide
private theorem k3_16_7_13 : krawtchouk3 16 7 13 = -1144 := by decide
private theorem k3_16_7_14 : krawtchouk3 16 7 14 = 572 := by decide
private theorem k3_16_7_15 : krawtchouk3 16 7 15 = 3575 := by decide
private theorem k3_16_7_16 : krawtchouk3 16 7 16 = -11440 := by decide
private theorem k3_16_10_0 : krawtchouk3 16 10 0 = 8200192 := by decide
private theorem k3_16_10_5 : krawtchouk3 16 10 5 = 3520 := by decide
private theorem k3_16_10_6 : krawtchouk3 16 10 6 = -7520 := by decide
private theorem k3_16_10_7 : krawtchouk3 16 10 7 = 448 := by decide
private theorem k3_16_10_8 : krawtchouk3 16 10 8 = 2800 := by decide
private theorem k3_16_10_9 : krawtchouk3 16 10 9 = -1274 := by decide
private theorem k3_16_10_10 : krawtchouk3 16 10 10 = -1163 := by decide
private theorem k3_16_10_11 : krawtchouk3 16 10 11 = 1837 := by decide
private theorem k3_16_10_12 : krawtchouk3 16 10 12 = -374 := by decide
private theorem k3_16_10_13 : krawtchouk3 16 10 13 = -2288 := by decide
private theorem k3_16_10_14 : krawtchouk3 16 10 14 = 5005 := by decide
private theorem k3_16_10_15 : krawtchouk3 16 10 15 = -7007 := by decide
private theorem k3_16_10_16 : krawtchouk3 16 10 16 = 8008 := by decide
private theorem k3_16_11_0 : krawtchouk3 16 11 0 = 8945664 := by decide
private theorem k3_16_11_5 : krawtchouk3 16 11 5 = -13440 := by decide
private theorem k3_16_11_6 : krawtchouk3 16 11 6 = -1920 := by decide
private theorem k3_16_11_7 : krawtchouk3 16 11 7 = 4704 := by decide
private theorem k3_16_11_8 : krawtchouk3 16 11 8 = -1344 := by decide
private theorem k3_16_11_9 : krawtchouk3 16 11 9 = -1596 := by decide
private theorem k3_16_11_10 : krawtchouk3 16 11 10 = 2004 := by decide
private theorem k3_16_11_11 : krawtchouk3 16 11 11 = -507 := by decide
private theorem k3_16_11_12 : krawtchouk3 16 11 12 = -1596 := by decide
private theorem k3_16_11_13 : krawtchouk3 16 11 13 = 3354 := by decide
private theorem k3_16_11_14 : krawtchouk3 16 11 14 = -4368 := by decide
private theorem k3_16_11_15 : krawtchouk3 16 11 15 = 4641 := by decide
private theorem k3_16_11_16 : krawtchouk3 16 11 16 = -4368 := by decide
private theorem k3_16_14_0 : krawtchouk3 16 14 0 = 1966080 := by decide
private theorem k3_16_14_5 : krawtchouk3 16 14 5 = 7680 := by decide
private theorem k3_16_14_6 : krawtchouk3 16 14 6 = -3840 := by decide
private theorem k3_16_14_7 : krawtchouk3 16 14 7 = 768 := by decide
private theorem k3_16_14_8 : krawtchouk3 16 14 8 = 768 := by decide
private theorem k3_16_14_9 : krawtchouk3 16 14 9 = -1248 := by decide
private theorem k3_16_14_10 : krawtchouk3 16 14 10 = 1200 := by decide
private theorem k3_16_14_11 : krawtchouk3 16 14 11 = -960 := by decide
private theorem k3_16_14_12 : krawtchouk3 16 14 12 = 696 := by decide
private theorem k3_16_14_13 : krawtchouk3 16 14 13 = -474 := by decide
private theorem k3_16_14_14 : krawtchouk3 16 14 14 = 309 := by decide
private theorem k3_16_14_15 : krawtchouk3 16 14 15 = -195 := by decide
private theorem k3_16_14_16 : krawtchouk3 16 14 16 = 120 := by decide
private theorem k3_16_15_0 : krawtchouk3 16 15 0 = 524288 := by decide
private theorem k3_16_15_5 : krawtchouk3 16 15 5 = -1024 := by decide
private theorem k3_16_15_6 : krawtchouk3 16 15 6 = -1024 := by decide
private theorem k3_16_15_7 : krawtchouk3 16 15 7 = 1280 := by decide
private theorem k3_16_15_8 : krawtchouk3 16 15 8 = -1024 := by decide
private theorem k3_16_15_9 : krawtchouk3 16 15 9 = 704 := by decide
private theorem k3_16_15_10 : krawtchouk3 16 15 10 = -448 := by decide
private theorem k3_16_15_11 : krawtchouk3 16 15 11 = 272 := by decide
private theorem k3_16_15_12 : krawtchouk3 16 15 12 = -160 := by decide
private theorem k3_16_15_13 : krawtchouk3 16 15 13 = 92 := by decide
private theorem k3_16_15_14 : krawtchouk3 16 15 14 = -52 := by decide
private theorem k3_16_15_15 : krawtchouk3 16 15 15 = 29 := by decide
private theorem k3_16_15_16 : krawtchouk3 16 15 16 = -16 := by decide
private theorem k3_16_16_0 : krawtchouk3 16 16 0 = 65536 := by decide
private theorem k3_16_16_5 : krawtchouk3 16 16 5 = -2048 := by decide
private theorem k3_16_16_6 : krawtchouk3 16 16 6 = 1024 := by decide
private theorem k3_16_16_7 : krawtchouk3 16 16 7 = -512 := by decide
private theorem k3_16_16_8 : krawtchouk3 16 16 8 = 256 := by decide
private theorem k3_16_16_9 : krawtchouk3 16 16 9 = -128 := by decide
private theorem k3_16_16_10 : krawtchouk3 16 16 10 = 64 := by decide
private theorem k3_16_16_11 : krawtchouk3 16 16 11 = -32 := by decide
private theorem k3_16_16_12 : krawtchouk3 16 16 12 = 16 := by decide
private theorem k3_16_16_13 : krawtchouk3 16 16 13 = -8 := by decide
private theorem k3_16_16_14 : krawtchouk3 16 16 14 = 4 := by decide
private theorem k3_16_16_15 : krawtchouk3 16 16 15 = -2 := by decide
private theorem k3_16_16_16 : krawtchouk3 16 16 16 = 1 := by decide
private theorem k4_6_1_0 : krawtchouk4 6 1 0 = 18 := by decide
private theorem k4_6_1_3 : krawtchouk4 6 1 3 = 6 := by decide
private theorem k4_6_1_4 : krawtchouk4 6 1 4 = 2 := by decide
private theorem k4_6_1_5 : krawtchouk4 6 1 5 = -2 := by decide
private theorem k4_6_1_6 : krawtchouk4 6 1 6 = -6 := by decide
private theorem k4_6_2_0 : krawtchouk4 6 2 0 = 135 := by decide
private theorem k4_6_2_3 : krawtchouk4 6 2 3 = 3 := by decide
private theorem k4_6_2_4 : krawtchouk4 6 2 4 = -9 := by decide
private theorem k4_6_2_5 : krawtchouk4 6 2 5 = -5 := by decide
private theorem k4_6_2_6 : krawtchouk4 6 2 6 = 15 := by decide
private theorem k4_6_3_0 : krawtchouk4 6 3 0 = 540 := by decide
private theorem k4_6_3_3 : krawtchouk4 6 3 3 = -28 := by decide
private theorem k4_6_3_4 : krawtchouk4 6 3 4 = -4 := by decide
private theorem k4_6_3_5 : krawtchouk4 6 3 5 = 20 := by decide
private theorem k4_6_3_6 : krawtchouk4 6 3 6 = -20 := by decide
private theorem k4_6_6_0 : krawtchouk4 6 6 0 = 729 := by decide
private theorem k4_6_6_3 : krawtchouk4 6 6 3 = -27 := by decide
private theorem k4_6_6_4 : krawtchouk4 6 6 4 = 9 := by decide
private theorem k4_6_6_5 : krawtchouk4 6 6 5 = -3 := by decide
private theorem k4_6_6_6 : krawtchouk4 6 6 6 = 1 := by decide
private theorem k4_7_1_0 : krawtchouk4 7 1 0 = 21 := by decide
private theorem k4_7_1_3 : krawtchouk4 7 1 3 = 9 := by decide
private theorem k4_7_1_4 : krawtchouk4 7 1 4 = 5 := by decide
private theorem k4_7_1_5 : krawtchouk4 7 1 5 = 1 := by decide
private theorem k4_7_1_6 : krawtchouk4 7 1 6 = -3 := by decide
private theorem k4_7_1_7 : krawtchouk4 7 1 7 = -7 := by decide
private theorem k4_7_2_0 : krawtchouk4 7 2 0 = 189 := by decide
private theorem k4_7_2_3 : krawtchouk4 7 2 3 = 21 := by decide
private theorem k4_7_2_4 : krawtchouk4 7 2 4 = -3 := by decide
private theorem k4_7_2_5 : krawtchouk4 7 2 5 = -11 := by decide
private theorem k4_7_2_6 : krawtchouk4 7 2 6 = -3 := by decide
private theorem k4_7_2_7 : krawtchouk4 7 2 7 = 21 := by decide
private theorem k4_7_3_0 : krawtchouk4 7 3 0 = 945 := by decide
private theorem k4_7_3_3 : krawtchouk4 7 3 3 = -19 := by decide
private theorem k4_7_3_4 : krawtchouk4 7 3 4 = -31 := by decide
private theorem k4_7_3_5 : krawtchouk4 7 3 5 = 5 := by decide
private theorem k4_7_3_6 : krawtchouk4 7 3 6 = 25 := by decide
private theorem k4_7_3_7 : krawtchouk4 7 3 7 = -35 := by decide
private theorem k4_7_4_0 : krawtchouk4 7 4 0 = 2835 := by decide
private theorem k4_7_4_3 : krawtchouk4 7 4 3 = -93 := by decide
private theorem k4_7_4_4 : krawtchouk4 7 4 4 = 19 := by decide
private theorem k4_7_4_5 : krawtchouk4 7 4 5 = 35 := by decide
private theorem k4_7_4_6 : krawtchouk4 7 4 6 = -45 := by decide
private theorem k4_7_4_7 : krawtchouk4 7 4 7 = 35 := by decide
private theorem k4_7_7_0 : krawtchouk4 7 7 0 = 2187 := by decide
private theorem k4_7_7_3 : krawtchouk4 7 7 3 = -81 := by decide
private theorem k4_7_7_4 : krawtchouk4 7 7 4 = 27 := by decide
private theorem k4_7_7_5 : krawtchouk4 7 7 5 = -9 := by decide
private theorem k4_7_7_6 : krawtchouk4 7 7 6 = 3 := by decide
private theorem k4_7_7_7 : krawtchouk4 7 7 7 = -1 := by decide
private theorem k4_8_1_0 : krawtchouk4 8 1 0 = 24 := by decide
private theorem k4_8_1_3 : krawtchouk4 8 1 3 = 12 := by decide
private theorem k4_8_1_4 : krawtchouk4 8 1 4 = 8 := by decide
private theorem k4_8_1_5 : krawtchouk4 8 1 5 = 4 := by decide
private theorem k4_8_1_6 : krawtchouk4 8 1 6 = 0 := by decide
private theorem k4_8_1_7 : krawtchouk4 8 1 7 = -4 := by decide
private theorem k4_8_1_8 : krawtchouk4 8 1 8 = -8 := by decide
private theorem k4_8_2_0 : krawtchouk4 8 2 0 = 252 := by decide
private theorem k4_8_2_3 : krawtchouk4 8 2 3 = 48 := by decide
private theorem k4_8_2_4 : krawtchouk4 8 2 4 = 12 := by decide
private theorem k4_8_2_5 : krawtchouk4 8 2 5 = -8 := by decide
private theorem k4_8_2_6 : krawtchouk4 8 2 6 = -12 := by decide
private theorem k4_8_2_7 : krawtchouk4 8 2 7 = 0 := by decide
private theorem k4_8_2_8 : krawtchouk4 8 2 8 = 28 := by decide
private theorem k4_8_3_0 : krawtchouk4 8 3 0 = 1512 := by decide
private theorem k4_8_3_3 : krawtchouk4 8 3 3 = 44 := by decide
private theorem k4_8_3_4 : krawtchouk4 8 3 4 = -40 := by decide
private theorem k4_8_3_5 : krawtchouk4 8 3 5 = -28 := by decide
private theorem k4_8_3_6 : krawtchouk4 8 3 6 = 16 := by decide
private theorem k4_8_3_7 : krawtchouk4 8 3 7 = 28 := by decide
private theorem k4_8_3_8 : krawtchouk4 8 3 8 = -56 := by decide
private theorem k4_8_4_0 : krawtchouk4 8 4 0 = 5670 := by decide
private theorem k4_8_4_3 : krawtchouk4 8 4 3 = -150 := by decide
private theorem k4_8_4_4 : krawtchouk4 8 4 4 = -74 := by decide
private theorem k4_8_4_5 : krawtchouk4 8 4 5 = 50 := by decide
private theorem k4_8_4_6 : krawtchouk4 8 4 6 = 30 := by decide
private theorem k4_8_4_7 : krawtchouk4 8 4 7 = -70 := by decide
private theorem k4_8_4_8 : krawtchouk4 8 4 8 = 70 := by decide
private theorem k4_8_5_0 : krawtchouk4 8 5 0 = 13608 := by decide
private theorem k4_8_5_3 : krawtchouk4 8 5 3 = -252 := by decide
private theorem k4_8_5_4 : krawtchouk4 8 5 4 = 120 := by decide
private theorem k4_8_5_5 : krawtchouk4 8 5 5 = 44 := by decide
private theorem k4_8_5_6 : krawtchouk4 8 5 6 = -96 := by decide
private theorem k4_8_5_7 : krawtchouk4 8 5 7 = 84 := by decide
private theorem k4_8_5_8 : krawtchouk4 8 5 8 = -56 := by decide
private theorem k4_8_7_0 : krawtchouk4 8 7 0 = 17496 := by decide
private theorem k4_8_7_4 : krawtchouk4 8 7 4 = -216 := by decide
private theorem k4_8_7_5 : krawtchouk4 8 7 5 = 108 := by decide
private theorem k4_8_7_6 : krawtchouk4 8 7 6 = -48 := by decide
private theorem k4_8_7_7 : krawtchouk4 8 7 7 = 20 := by decide
private theorem k4_8_7_8 : krawtchouk4 8 7 8 = -8 := by decide
private theorem k4_8_8_0 : krawtchouk4 8 8 0 = 6561 := by decide
private theorem k4_8_8_3 : krawtchouk4 8 8 3 = -243 := by decide
private theorem k4_8_8_4 : krawtchouk4 8 8 4 = 81 := by decide
private theorem k4_8_8_5 : krawtchouk4 8 8 5 = -27 := by decide
private theorem k4_8_8_6 : krawtchouk4 8 8 6 = 9 := by decide
private theorem k4_8_8_7 : krawtchouk4 8 8 7 = -3 := by decide
private theorem k4_8_8_8 : krawtchouk4 8 8 8 = 1 := by decide
private theorem k4_9_1_0 : krawtchouk4 9 1 0 = 27 := by decide
private theorem k4_9_1_3 : krawtchouk4 9 1 3 = 15 := by decide
private theorem k4_9_1_4 : krawtchouk4 9 1 4 = 11 := by decide
private theorem k4_9_1_5 : krawtchouk4 9 1 5 = 7 := by decide
private theorem k4_9_1_6 : krawtchouk4 9 1 6 = 3 := by decide
private theorem k4_9_1_7 : krawtchouk4 9 1 7 = -1 := by decide
private theorem k4_9_1_8 : krawtchouk4 9 1 8 = -5 := by decide
private theorem k4_9_1_9 : krawtchouk4 9 1 9 = -9 := by decide
private theorem k4_9_2_0 : krawtchouk4 9 2 0 = 324 := by decide
private theorem k4_9_2_4 : krawtchouk4 9 2 4 = 36 := by decide
private theorem k4_9_2_5 : krawtchouk4 9 2 5 = 4 := by decide
private theorem k4_9_2_6 : krawtchouk4 9 2 6 = -12 := by decide
private theorem k4_9_2_7 : krawtchouk4 9 2 7 = -12 := by decide
private theorem k4_9_2_8 : krawtchouk4 9 2 8 = 4 := by decide
private theorem k4_9_2_9 : krawtchouk4 9 2 9 = 36 := by decide
private theorem k4_9_3_0 : krawtchouk4 9 3 0 = 2268 := by decide
private theorem k4_9_3_3 : krawtchouk4 9 3 3 = 188 := by decide
private theorem k4_9_3_4 : krawtchouk4 9 3 4 = -4 := by decide
private theorem k4_9_3_5 : krawtchouk4 9 3 5 = -52 := by decide
private theorem k4_9_3_6 : krawtchouk4 9 3 6 = -20 := by decide
private theorem k4_9_3_7 : krawtchouk4 9 3 7 = 28 := by decide
private theorem k4_9_3_8 : krawtchouk4 9 3 8 = 28 := by decide
private theorem k4_9_3_9 : krawtchouk4 9 3 9 = -84 := by decide
private theorem k4_9_4_0 : krawtchouk4 9 4 0 = 10206 := by decide
private theorem k4_9_4_3 : krawtchouk4 9 4 3 = -18 := by decide
private theorem k4_9_4_4 : krawtchouk4 9 4 4 = -194 := by decide
private theorem k4_9_4_5 : krawtchouk4 9 4 5 = -34 := by decide
private theorem k4_9_4_6 : krawtchouk4 9 4 6 = 78 := by decide
private theorem k4_9_4_7 : krawtchouk4 9 4 7 = 14 := by decide
private theorem k4_9_4_8 : krawtchouk4 9 4 8 = -98 := by decide
private theorem k4_9_4_9 : krawtchouk4 9 4 9 = 126 := by decide
private theorem k4_9_5_0 : krawtchouk4 9 5 0 = 30618 := by decide
private theorem k4_9_5_3 : krawtchouk4 9 5 3 = -702 := by decide
private theorem k4_9_5_4 : krawtchouk4 9 5 4 = -102 := by decide
private theorem k4_9_5_5 : krawtchouk4 9 5 5 = 194 := by decide
private theorem k4_9_5_6 : krawtchouk4 9 5 6 = -6 := by decide
private theorem k4_9_5_7 : krawtchouk4 9 5 7 = -126 := by decide
private theorem k4_9_5_8 : krawtchouk4 9 5 8 = 154 := by decide
private theorem k4_9_5_9 : krawtchouk4 9 5 9 = -126 := by decide
private theorem k4_9_6_0 : krawtchouk4 9 6 0 = 61236 := by decide
private theorem k4_9_6_3 : krawtchouk4 9 6 3 = -540 := by decide
private theorem k4_9_6_4 : krawtchouk4 9 6 4 = 468 := by decide
private theorem k4_9_6_5 : krawtchouk4 9 6 5 = -12 := by decide
private theorem k4_9_6_6 : krawtchouk4 9 6 6 = -188 := by decide
private theorem k4_9_6_7 : krawtchouk4 9 6 7 = 196 := by decide
private theorem k4_9_6_8 : krawtchouk4 9 6 8 = -140 := by decide
private theorem k4_9_6_9 : krawtchouk4 9 6 9 = 84 := by decide
private theorem k4_9_8_0 : krawtchouk4 9 8 0 = 59049 := by decide
private theorem k4_9_8_4 : krawtchouk4 9 8 4 = -567 := by decide
private theorem k4_9_8_5 : krawtchouk4 9 8 5 = 297 := by decide
private theorem k4_9_8_6 : krawtchouk4 9 8 6 = -135 := by decide
private theorem k4_9_8_7 : krawtchouk4 9 8 7 = 57 := by decide
private theorem k4_9_8_8 : krawtchouk4 9 8 8 = -23 := by decide
private theorem k4_9_8_9 : krawtchouk4 9 8 9 = 9 := by decide
private theorem k4_9_9_0 : krawtchouk4 9 9 0 = 19683 := by decide
private theorem k4_9_9_3 : krawtchouk4 9 9 3 = -729 := by decide
private theorem k4_9_9_4 : krawtchouk4 9 9 4 = 243 := by decide
private theorem k4_9_9_5 : krawtchouk4 9 9 5 = -81 := by decide
private theorem k4_9_9_6 : krawtchouk4 9 9 6 = 27 := by decide
private theorem k4_9_9_7 : krawtchouk4 9 9 7 = -9 := by decide
private theorem k4_9_9_8 : krawtchouk4 9 9 8 = 3 := by decide
private theorem k4_9_9_9 : krawtchouk4 9 9 9 = -1 := by decide
private theorem k4_10_2_0 : krawtchouk4 10 2 0 = 405 := by decide
private theorem k4_10_2_3 : krawtchouk4 10 2 3 = 129 := by decide
private theorem k4_10_2_4 : krawtchouk4 10 2 4 = 69 := by decide
private theorem k4_10_2_5 : krawtchouk4 10 2 5 = 25 := by decide
private theorem k4_10_2_6 : krawtchouk4 10 2 6 = -3 := by decide
private theorem k4_10_2_7 : krawtchouk4 10 2 7 = -15 := by decide
private theorem k4_10_2_8 : krawtchouk4 10 2 8 = -11 := by decide
private theorem k4_10_2_9 : krawtchouk4 10 2 9 = 9 := by decide
private theorem k4_10_2_10 : krawtchouk4 10 2 10 = 45 := by decide
private theorem k4_10_3_0 : krawtchouk4 10 3 0 = 3240 := by decide
private theorem k4_10_3_3 : krawtchouk4 10 3 3 = 440 := by decide
private theorem k4_10_3_4 : krawtchouk4 10 3 4 = 104 := by decide
private theorem k4_10_3_5 : krawtchouk4 10 3 5 = -40 := by decide
private theorem k4_10_3_6 : krawtchouk4 10 3 6 = -56 := by decide
private theorem k4_10_3_7 : krawtchouk4 10 3 7 = -8 := by decide
private theorem k4_10_3_8 : krawtchouk4 10 3 8 = 40 := by decide
private theorem k4_10_3_9 : krawtchouk4 10 3 9 = 24 := by decide
private theorem k4_10_3_10 : krawtchouk4 10 3 10 = -120 := by decide
private theorem k4_10_4_0 : krawtchouk4 10 4 0 = 17010 := by decide
private theorem k4_10_4_3 : krawtchouk4 10 4 3 = 546 := by decide
private theorem k4_10_4_4 : krawtchouk4 10 4 4 = -206 := by decide
private theorem k4_10_4_5 : krawtchouk4 10 4 5 = -190 := by decide
private theorem k4_10_4_6 : krawtchouk4 10 4 6 = 18 := by decide
private theorem k4_10_4_7 : krawtchouk4 10 4 7 = 98 := by decide
private theorem k4_10_4_8 : krawtchouk4 10 4 8 = -14 := by decide
private theorem k4_10_4_9 : krawtchouk4 10 4 9 = -126 := by decide
private theorem k4_10_4_10 : krawtchouk4 10 4 10 = 210 := by decide
private theorem k4_10_5_0 : krawtchouk4 10 5 0 = 61236 := by decide
private theorem k4_10_5_3 : krawtchouk4 10 5 3 = -756 := by decide
private theorem k4_10_5_4 : krawtchouk4 10 5 4 = -684 := by decide
private theorem k4_10_5_5 : krawtchouk4 10 5 5 = 92 := by decide
private theorem k4_10_5_6 : krawtchouk4 10 5 6 = 228 := by decide
private theorem k4_10_5_7 : krawtchouk4 10 5 7 = -84 := by decide
private theorem k4_10_5_8 : krawtchouk4 10 5 8 = -140 := by decide
private theorem k4_10_5_9 : krawtchouk4 10 5 9 = 252 := by decide
private theorem k4_10_5_10 : krawtchouk4 10 5 10 = -252 := by decide
private theorem k4_10_6_0 : krawtchouk4 10 6 0 = 153090 := by decide
private theorem k4_10_6_3 : krawtchouk4 10 6 3 = -2646 := by decide
private theorem k4_10_6_4 : krawtchouk4 10 6 4 = 162 := by decide
private theorem k4_10_6_5 : krawtchouk4 10 6 5 = 570 := by decide
private theorem k4_10_6_6 : krawtchouk4 10 6 6 = -206 := by decide
private theorem k4_10_6_7 : krawtchouk4 10 6 7 = -182 := by decide
private theorem k4_10_6_8 : krawtchouk4 10 6 8 = 322 := by decide
private theorem k4_10_6_9 : krawtchouk4 10 6 9 = -294 := by decide
private theorem k4_10_6_10 : krawtchouk4 10 6 10 = 210 := by decide
private theorem k4_10_9_0 : krawtchouk4 10 9 0 = 196830 := by decide
private theorem k4_10_9_3 : krawtchouk4 10 9 3 = 1458 := by decide
private theorem k4_10_9_4 : krawtchouk4 10 9 4 = -1458 := by decide
private theorem k4_10_9_5 : krawtchouk4 10 9 5 = 810 := by decide
private theorem k4_10_9_6 : krawtchouk4 10 9 6 = -378 := by decide
private theorem k4_10_9_7 : krawtchouk4 10 9 7 = 162 := by decide
private theorem k4_10_9_8 : krawtchouk4 10 9 8 = -66 := by decide
private theorem k4_10_9_9 : krawtchouk4 10 9 9 = 26 := by decide
private theorem k4_10_9_10 : krawtchouk4 10 9 10 = -10 := by decide
private theorem k4_10_10_0 : krawtchouk4 10 10 0 = 59049 := by decide
private theorem k4_10_10_3 : krawtchouk4 10 10 3 = -2187 := by decide
private theorem k4_10_10_4 : krawtchouk4 10 10 4 = 729 := by decide
private theorem k4_10_10_5 : krawtchouk4 10 10 5 = -243 := by decide
private theorem k4_10_10_6 : krawtchouk4 10 10 6 = 81 := by decide
private theorem k4_10_10_7 : krawtchouk4 10 10 7 = -27 := by decide
private theorem k4_10_10_8 : krawtchouk4 10 10 8 = 9 := by decide
private theorem k4_10_10_9 : krawtchouk4 10 10 9 = -3 := by decide
private theorem k4_10_10_10 : krawtchouk4 10 10 10 = 1 := by decide
private theorem k4_11_1_0 : krawtchouk4 11 1 0 = 33 := by decide
private theorem k4_11_1_5 : krawtchouk4 11 1 5 = 13 := by decide
private theorem k4_11_1_6 : krawtchouk4 11 1 6 = 9 := by decide
private theorem k4_11_1_7 : krawtchouk4 11 1 7 = 5 := by decide
private theorem k4_11_1_8 : krawtchouk4 11 1 8 = 1 := by decide
private theorem k4_11_1_9 : krawtchouk4 11 1 9 = -3 := by decide
private theorem k4_11_1_10 : krawtchouk4 11 1 10 = -7 := by decide
private theorem k4_11_1_11 : krawtchouk4 11 1 11 = -11 := by decide
private theorem k4_11_2_0 : krawtchouk4 11 2 0 = 495 := by decide
private theorem k4_11_2_4 : krawtchouk4 11 2 4 = 111 := by decide
private theorem k4_11_2_5 : krawtchouk4 11 2 5 = 55 := by decide
private theorem k4_11_2_6 : krawtchouk4 11 2 6 = 15 := by decide
private theorem k4_11_2_7 : krawtchouk4 11 2 7 = -9 := by decide
private theorem k4_11_2_8 : krawtchouk4 11 2 8 = -17 := by decide
private theorem k4_11_2_9 : krawtchouk4 11 2 9 = -9 := by decide
private theorem k4_11_2_10 : krawtchouk4 11 2 10 = 15 := by decide
private theorem k4_11_2_11 : krawtchouk4 11 2 11 = 55 := by decide
private theorem k4_11_3_0 : krawtchouk4 11 3 0 = 4455 := by decide
private theorem k4_11_3_3 : krawtchouk4 11 3 3 = 827 := by decide
private theorem k4_11_3_4 : krawtchouk4 11 3 4 = 311 := by decide
private theorem k4_11_3_5 : krawtchouk4 11 3 5 = 35 := by decide
private theorem k4_11_3_6 : krawtchouk4 11 3 6 = -65 := by decide
private theorem k4_11_3_7 : krawtchouk4 11 3 7 = -53 := by decide
private theorem k4_11_3_8 : krawtchouk4 11 3 8 = 7 := by decide
private theorem k4_11_3_9 : krawtchouk4 11 3 9 = 51 := by decide
private theorem k4_11_3_10 : krawtchouk4 11 3 10 = 15 := by decide
private theorem k4_11_3_11 : krawtchouk4 11 3 11 = -165 := by decide
private theorem k4_11_4_0 : krawtchouk4 11 4 0 = 26730 := by decide
private theorem k4_11_4_3 : krawtchouk4 11 4 3 = 1866 := by decide
private theorem k4_11_4_4 : krawtchouk4 11 4 4 = 106 := by decide
private theorem k4_11_4_5 : krawtchouk4 11 4 5 = -310 := by decide
private theorem k4_11_4_6 : krawtchouk4 11 4 6 = -150 := by decide
private theorem k4_11_4_7 : krawtchouk4 11 4 7 = 74 := by decide
private theorem k4_11_4_8 : krawtchouk4 11 4 8 = 106 := by decide
private theorem k4_11_4_9 : krawtchouk4 11 4 9 = -54 := by decide
private theorem k4_11_4_10 : krawtchouk4 11 4 10 = -150 := by decide
private theorem k4_11_4_11 : krawtchouk4 11 4 11 = 330 := by decide
private theorem k4_11_5_0 : krawtchouk4 11 5 0 = 112266 := by decide
private theorem k4_11_5_3 : krawtchouk4 11 5 3 = 882 := by decide
private theorem k4_11_5_4 : krawtchouk4 11 5 4 = -1302 := by decide
private theorem k4_11_5_5 : krawtchouk4 11 5 5 = -478 := by decide
private theorem k4_11_5_6 : krawtchouk4 11 5 6 = 282 := by decide
private theorem k4_11_5_7 : krawtchouk4 11 5 7 = 210 := by decide
private theorem k4_11_5_8 : krawtchouk4 11 5 8 = -182 := by decide
private theorem k4_11_5_9 : krawtchouk4 11 5 9 = -126 := by decide
private theorem k4_11_5_10 : krawtchouk4 11 5 10 = 378 := by decide
private theorem k4_11_5_11 : krawtchouk4 11 5 11 = -462 := by decide
private theorem k4_11_6_0 : krawtchouk4 11 6 0 = 336798 := by decide
private theorem k4_11_6_3 : krawtchouk4 11 6 3 = -4914 := by decide
private theorem k4_11_6_4 : krawtchouk4 11 6 4 = -1890 := by decide
private theorem k4_11_6_5 : krawtchouk4 11 6 5 = 846 := by decide
private theorem k4_11_6_6 : krawtchouk4 11 6 6 = 478 := by decide
private theorem k4_11_6_7 : krawtchouk4 11 6 7 = -434 := by decide
private theorem k4_11_6_8 : krawtchouk4 11 6 8 = -98 := by decide
private theorem k4_11_6_9 : krawtchouk4 11 6 9 = 462 := by decide
private theorem k4_11_6_10 : krawtchouk4 11 6 10 = -546 := by decide
private theorem k4_11_6_11 : krawtchouk4 11 6 11 = 462 := by decide
private theorem k4_11_7_0 : krawtchouk4 11 7 0 = 721710 := by decide
private theorem k4_11_7_3 : krawtchouk4 11 7 3 = -8586 := by decide
private theorem k4_11_7_4 : krawtchouk4 11 7 4 = 1998 := by decide
private theorem k4_11_7_5 : krawtchouk4 11 7 5 = 1350 := by decide
private theorem k4_11_7_6 : krawtchouk4 11 7 6 = -930 := by decide
private theorem k4_11_7_7 : krawtchouk4 11 7 7 = -106 := by decide
private theorem k4_11_7_8 : krawtchouk4 11 7 8 = 622 := by decide
private theorem k4_11_7_9 : krawtchouk4 11 7 9 = -666 := by decide
private theorem k4_11_7_10 : krawtchouk4 11 7 10 = 510 := by decide
private theorem k4_11_7_11 : krawtchouk4 11 7 11 = -330 := by decide
private theorem k4_11_8_0 : krawtchouk4 11 8 0 = 1082565 := by decide
private theorem k4_11_8_5 : krawtchouk4 11 8 5 = -1755 := by decide
private theorem k4_11_8_6 : krawtchouk4 11 8 6 = -315 := by decide
private theorem k4_11_8_7 : krawtchouk4 11 8 7 = 933 := by decide
private theorem k4_11_8_8 : krawtchouk4 11 8 8 = -827 := by decide
private theorem k4_11_8_9 : krawtchouk4 11 8 9 = 549 := by decide
private theorem k4_11_8_10 : krawtchouk4 11 8 10 = -315 := by decide
private theorem k4_11_8_11 : krawtchouk4 11 8 11 = 165 := by decide
private theorem k4_11_9_0 : krawtchouk4 11 9 0 = 1082565 := by decide
private theorem k4_11_9_4 : krawtchouk4 11 9 4 = -2187 := by decide
private theorem k4_11_9_5 : krawtchouk4 11 9 5 = -1215 := by decide
private theorem k4_11_9_6 : krawtchouk4 11 9 6 = 1485 := by decide
private theorem k4_11_9_7 : krawtchouk4 11 9 7 = -999 := by decide
private theorem k4_11_9_8 : krawtchouk4 11 9 8 = 549 := by decide
private theorem k4_11_9_9 : krawtchouk4 11 9 9 = -271 := by decide
private theorem k4_11_9_10 : krawtchouk4 11 9 10 = 125 := by decide
private theorem k4_11_9_11 : krawtchouk4 11 9 11 = -55 := by decide
private theorem k4_11_10_0 : krawtchouk4 11 10 0 = 649539 := by decide
private theorem k4_11_10_3 : krawtchouk4 11 10 3 = 2187 := by decide
private theorem k4_11_10_4 : krawtchouk4 11 10 4 = -3645 := by decide
private theorem k4_11_10_5 : krawtchouk4 11 10 5 = 2187 := by decide
private theorem k4_11_10_6 : krawtchouk4 11 10 6 = -1053 := by decide
private theorem k4_11_10_7 : krawtchouk4 11 10 7 = 459 := by decide
private theorem k4_11_10_8 : krawtchouk4 11 10 8 = -189 := by decide
private theorem k4_11_10_9 : krawtchouk4 11 10 9 = 75 := by decide
private theorem k4_11_10_10 : krawtchouk4 11 10 10 = -29 := by decide
private theorem k4_11_10_11 : krawtchouk4 11 10 11 = 11 := by decide
private theorem k4_11_11_0 : krawtchouk4 11 11 0 = 177147 := by decide
private theorem k4_11_11_3 : krawtchouk4 11 11 3 = -6561 := by decide
private theorem k4_11_11_4 : krawtchouk4 11 11 4 = 2187 := by decide
private theorem k4_11_11_5 : krawtchouk4 11 11 5 = -729 := by decide
private theorem k4_11_11_6 : krawtchouk4 11 11 6 = 243 := by decide
private theorem k4_11_11_7 : krawtchouk4 11 11 7 = -81 := by decide
private theorem k4_11_11_8 : krawtchouk4 11 11 8 = 27 := by decide
private theorem k4_11_11_9 : krawtchouk4 11 11 9 = -9 := by decide
private theorem k4_11_11_10 : krawtchouk4 11 11 10 = 3 := by decide
private theorem k4_11_11_11 : krawtchouk4 11 11 11 = -1 := by decide
private theorem k4_12_2_0 : krawtchouk4 12 2 0 = 594 := by decide
private theorem k4_12_2_4 : krawtchouk4 12 2 4 = 162 := by decide
private theorem k4_12_2_5 : krawtchouk4 12 2 5 = 94 := by decide
private theorem k4_12_2_6 : krawtchouk4 12 2 6 = 42 := by decide
private theorem k4_12_2_7 : krawtchouk4 12 2 7 = 6 := by decide
private theorem k4_12_2_8 : krawtchouk4 12 2 8 = -14 := by decide
private theorem k4_12_2_9 : krawtchouk4 12 2 9 = -18 := by decide
private theorem k4_12_2_10 : krawtchouk4 12 2 10 = -6 := by decide
private theorem k4_12_2_11 : krawtchouk4 12 2 11 = 22 := by decide
private theorem k4_12_2_12 : krawtchouk4 12 2 12 = 66 := by decide
private theorem k4_12_3_0 : krawtchouk4 12 3 0 = 5940 := by decide
private theorem k4_12_3_3 : krawtchouk4 12 3 3 = 1376 := by decide
private theorem k4_12_3_4 : krawtchouk4 12 3 4 = 644 := by decide
private theorem k4_12_3_5 : krawtchouk4 12 3 5 = 200 := by decide
private theorem k4_12_3_6 : krawtchouk4 12 3 6 = -20 := by decide
private theorem k4_12_3_7 : krawtchouk4 12 3 7 = -80 := by decide
private theorem k4_12_3_8 : krawtchouk4 12 3 8 = -44 := by decide
private theorem k4_12_3_9 : krawtchouk4 12 3 9 = 24 := by decide
private theorem k4_12_3_10 : krawtchouk4 12 3 10 = 60 := by decide
private theorem k4_12_3_11 : krawtchouk4 12 3 11 = 0 := by decide
private theorem k4_12_3_12 : krawtchouk4 12 3 12 = -220 := by decide
private theorem k4_12_4_0 : krawtchouk4 12 4 0 = 40095 := by decide
private theorem k4_12_4_3 : krawtchouk4 12 4 3 = 4347 := by decide
private theorem k4_12_4_4 : krawtchouk4 12 4 4 = 1039 := by decide
private theorem k4_12_4_5 : krawtchouk4 12 4 5 = -205 := by decide
private theorem k4_12_4_6 : krawtchouk4 12 4 6 = -345 := by decide
private theorem k4_12_4_7 : krawtchouk4 12 4 7 = -85 := by decide
private theorem k4_12_4_8 : krawtchouk4 12 4 8 = 127 := by decide
private theorem k4_12_4_9 : krawtchouk4 12 4 9 = 99 := by decide
private theorem k4_12_4_10 : krawtchouk4 12 4 10 = -105 := by decide
private theorem k4_12_4_11 : krawtchouk4 12 4 11 = -165 := by decide
private theorem k4_12_4_12 : krawtchouk4 12 4 12 = 495 := by decide
private theorem k4_12_5_0 : krawtchouk4 12 5 0 = 192456 := by decide
private theorem k4_12_5_3 : krawtchouk4 12 5 3 = 6480 := by decide
private theorem k4_12_5_4 : krawtchouk4 12 5 4 = -984 := by decide
private theorem k4_12_5_5 : krawtchouk4 12 5 5 = -1408 := by decide
private theorem k4_12_5_6 : krawtchouk4 12 5 6 = -168 := by decide
private theorem k4_12_5_7 : krawtchouk4 12 5 7 = 432 := by decide
private theorem k4_12_5_8 : krawtchouk4 12 5 8 = 136 := by decide
private theorem k4_12_5_9 : krawtchouk4 12 5 9 = -288 := by decide
private theorem k4_12_5_10 : krawtchouk4 12 5 10 = -72 := by decide
private theorem k4_12_5_11 : krawtchouk4 12 5 11 = 528 := by decide
private theorem k4_12_5_12 : krawtchouk4 12 5 12 = -792 := by decide
private theorem k4_12_6_0 : krawtchouk4 12 6 0 = 673596 := by decide
private theorem k4_12_6_3 : krawtchouk4 12 6 3 = -2268 := by decide
private theorem k4_12_6_4 : krawtchouk4 12 6 4 = -5796 := by decide
private theorem k4_12_6_5 : krawtchouk4 12 6 5 = -588 := by decide
private theorem k4_12_6_6 : krawtchouk4 12 6 6 = 1324 := by decide
private theorem k4_12_6_7 : krawtchouk4 12 6 7 = 196 := by decide
private theorem k4_12_6_8 : krawtchouk4 12 6 8 = -644 := by decide
private theorem k4_12_6_9 : krawtchouk4 12 6 9 = 84 := by decide
private theorem k4_12_6_10 : krawtchouk4 12 6 10 = 588 := by decide
private theorem k4_12_6_11 : krawtchouk4 12 6 11 = -924 := by decide
private theorem k4_12_6_12 : krawtchouk4 12 6 12 = 924 := by decide
private theorem k4_12_7_0 : krawtchouk4 12 7 0 = 1732104 := by decide
private theorem k4_12_7_3 : krawtchouk4 12 7 3 = -23328 := by decide
private theorem k4_12_7_4 : krawtchouk4 12 7 4 = -3672 := by decide
private theorem k4_12_7_5 : krawtchouk4 12 7 5 = 3888 := by decide
private theorem k4_12_7_6 : krawtchouk4 12 7 6 = 504 := by decide
private theorem k4_12_7_7 : krawtchouk4 12 7 7 = -1408 := by decide
private theorem k4_12_7_8 : krawtchouk4 12 7 8 = 328 := by decide
private theorem k4_12_7_9 : krawtchouk4 12 7 9 = 720 := by decide
private theorem k4_12_7_10 : krawtchouk4 12 7 10 = -1128 := by decide
private theorem k4_12_7_11 : krawtchouk4 12 7 11 = 1056 := by decide
private theorem k4_12_7_12 : krawtchouk4 12 7 12 = -792 := by decide
private theorem k4_12_8_0 : krawtchouk4 12 8 0 = 3247695 := by decide
private theorem k4_12_8_3 : krawtchouk4 12 8 3 = -24057 := by decide
private theorem k4_12_8_4 : krawtchouk4 12 8 4 = 10287 := by decide
private theorem k4_12_8_5 : krawtchouk4 12 8 5 = 2295 := by decide
private theorem k4_12_8_6 : krawtchouk4 12 8 6 = -3105 := by decide
private theorem k4_12_8_7 : krawtchouk4 12 8 7 = 615 := by decide
private theorem k4_12_8_8 : krawtchouk4 12 8 8 = 1039 := by decide
private theorem k4_12_8_9 : krawtchouk4 12 8 9 = -1449 := by decide
private theorem k4_12_8_10 : krawtchouk4 12 8 10 = 1215 := by decide
private theorem k4_12_8_11 : krawtchouk4 12 8 11 = -825 := by decide
private theorem k4_12_8_12 : krawtchouk4 12 8 12 = 495 := by decide
private theorem k4_12_9_0 : krawtchouk4 12 9 0 = 4330260 := by decide
private theorem k4_12_9_5 : krawtchouk4 12 9 5 = -6480 := by decide
private theorem k4_12_9_6 : krawtchouk4 12 9 6 = 540 := by decide
private theorem k4_12_9_7 : krawtchouk4 12 9 7 = 1800 := by decide
private theorem k4_12_9_8 : krawtchouk4 12 9 8 = -1932 := by decide
private theorem k4_12_9_9 : krawtchouk4 12 9 9 = 1376 := by decide
private theorem k4_12_9_10 : krawtchouk4 12 9 10 = -820 := by decide
private theorem k4_12_9_11 : krawtchouk4 12 9 11 = 440 := by decide
private theorem k4_12_9_12 : krawtchouk4 12 9 12 = -220 := by decide
private theorem k4_12_10_0 : krawtchouk4 12 10 0 = 3897234 := by decide
private theorem k4_12_10_4 : krawtchouk4 12 10 4 = -10206 := by decide
private theorem k4_12_10_5 : krawtchouk4 12 10 5 = -1458 := by decide
private theorem k4_12_10_6 : krawtchouk4 12 10 6 = 3402 := by decide
private theorem k4_12_10_7 : krawtchouk4 12 10 7 = -2538 := by decide
private theorem k4_12_10_8 : krawtchouk4 12 10 8 = 1458 := by decide
private theorem k4_12_10_9 : krawtchouk4 12 10 9 = -738 := by decide
private theorem k4_12_10_10 : krawtchouk4 12 10 10 = 346 := by decide
private theorem k4_12_10_11 : krawtchouk4 12 10 11 = -154 := by decide
private theorem k4_12_10_12 : krawtchouk4 12 10 12 = 66 := by decide
private theorem k4_12_11_0 : krawtchouk4 12 11 0 = 2125764 := by decide
private theorem k4_12_11_3 : krawtchouk4 12 11 3 = 0 := by decide
private theorem k4_12_11_4 : krawtchouk4 12 11 4 = -8748 := by decide
private theorem k4_12_11_5 : krawtchouk4 12 11 5 = 5832 := by decide
private theorem k4_12_11_6 : krawtchouk4 12 11 6 = -2916 := by decide
private theorem k4_12_11_7 : krawtchouk4 12 11 7 = 1296 := by decide
private theorem k4_12_11_8 : krawtchouk4 12 11 8 = -540 := by decide
private theorem k4_12_11_9 : krawtchouk4 12 11 9 = 216 := by decide
private theorem k4_12_11_10 : krawtchouk4 12 11 10 = -84 := by decide
private theorem k4_12_11_11 : krawtchouk4 12 11 11 = 32 := by decide
private theorem k4_12_11_12 : krawtchouk4 12 11 12 = -12 := by decide
private theorem k4_12_12_0 : krawtchouk4 12 12 0 = 531441 := by decide
private theorem k4_12_12_3 : krawtchouk4 12 12 3 = -19683 := by decide
private theorem k4_12_12_4 : krawtchouk4 12 12 4 = 6561 := by decide
private theorem k4_12_12_5 : krawtchouk4 12 12 5 = -2187 := by decide
private theorem k4_12_12_6 : krawtchouk4 12 12 6 = 729 := by decide
private theorem k4_12_12_7 : krawtchouk4 12 12 7 = -243 := by decide
private theorem k4_12_12_8 : krawtchouk4 12 12 8 = 81 := by decide
private theorem k4_12_12_9 : krawtchouk4 12 12 9 = -27 := by decide
private theorem k4_12_12_10 : krawtchouk4 12 12 10 = 9 := by decide
private theorem k4_12_12_11 : krawtchouk4 12 12 11 = -3 := by decide
private theorem k4_12_12_12 : krawtchouk4 12 12 12 = 1 := by decide
private theorem k5_7_2_0 : krawtchouk5 7 2 0 = 336 := by decide
private theorem k5_7_2_3 : krawtchouk5 7 2 3 = 51 := by decide
private theorem k5_7_2_4 : krawtchouk5 7 2 4 = 6 := by decide
private theorem k5_7_2_5 : krawtchouk5 7 2 5 = -14 := by decide
private theorem k5_7_2_6 : krawtchouk5 7 2 6 = -9 := by decide
private theorem k5_7_2_7 : krawtchouk5 7 2 7 = 21 := by decide
private theorem k5_7_3_0 : krawtchouk5 7 3 0 = 2240 := by decide
private theorem k5_7_3_3 : krawtchouk5 7 3 3 = 15 := by decide
private theorem k5_7_3_4 : krawtchouk5 7 3 4 = -60 := by decide
private theorem k5_7_3_5 : krawtchouk5 7 3 5 = -10 := by decide
private theorem k5_7_3_6 : krawtchouk5 7 3 6 = 40 := by decide
private theorem k5_7_3_7 : krawtchouk5 7 3 7 = -35 := by decide
private theorem k5_7_4_0 : krawtchouk5 7 4 0 = 8960 := by decide
private theorem k5_7_4_3 : krawtchouk5 7 4 3 = -240 := by decide
private theorem k5_7_4_4 : krawtchouk5 7 4 4 = -15 := by decide
private theorem k5_7_4_5 : krawtchouk5 7 4 5 = 85 := by decide
private theorem k5_7_4_6 : krawtchouk5 7 4 6 = -65 := by decide
private theorem k5_7_4_7 : krawtchouk5 7 4 7 = 35 := by decide
private theorem k5_7_7_0 : krawtchouk5 7 7 0 = 16384 := by decide
private theorem k5_7_7_3 : krawtchouk5 7 7 3 = -256 := by decide
private theorem k5_7_7_4 : krawtchouk5 7 7 4 = 64 := by decide
private theorem k5_7_7_5 : krawtchouk5 7 7 5 = -16 := by decide
private theorem k5_7_7_6 : krawtchouk5 7 7 6 = 4 := by decide
private theorem k5_7_7_7 : krawtchouk5 7 7 7 = -1 := by decide
private theorem k5_8_2_0 : krawtchouk5 8 2 0 = 448 := by decide
private theorem k5_8_2_3 : krawtchouk5 8 2 3 = 103 := by decide
private theorem k5_8_2_4 : krawtchouk5 8 2 4 = 38 := by decide
private theorem k5_8_2_5 : krawtchouk5 8 2 5 = -2 := by decide
private theorem k5_8_2_6 : krawtchouk5 8 2 6 = -17 := by decide
private theorem k5_8_2_7 : krawtchouk5 8 2 7 = -7 := by decide
private theorem k5_8_2_8 : krawtchouk5 8 2 8 = 28 := by decide
private theorem k5_8_3_0 : krawtchouk5 8 3 0 = 3584 := by decide
private theorem k5_8_3_3 : krawtchouk5 8 3 3 = 219 := by decide
private theorem k5_8_3_4 : krawtchouk5 8 3 4 = -36 := by decide
private theorem k5_8_3_5 : krawtchouk5 8 3 5 = -66 := by decide
private theorem k5_8_3_6 : krawtchouk5 8 3 6 = 4 := by decide
private theorem k5_8_3_7 : krawtchouk5 8 3 7 = 49 := by decide
private theorem k5_8_3_8 : krawtchouk5 8 3 8 = -56 := by decide
private theorem k5_8_4_0 : krawtchouk5 8 4 0 = 17920 := by decide
private theorem k5_8_4_3 : krawtchouk5 8 4 3 = -180 := by decide
private theorem k5_8_4_4 : krawtchouk5 8 4 4 = -255 := by decide
private theorem k5_8_4_5 : krawtchouk5 8 4 5 = 45 := by decide
private theorem k5_8_4_6 : krawtchouk5 8 4 6 = 95 := by decide
private theorem k5_8_4_7 : krawtchouk5 8 4 7 = -105 := by decide
private theorem k5_8_4_8 : krawtchouk5 8 4 8 = 70 := by decide
private theorem k5_8_5_0 : krawtchouk5 8 5 0 = 57344 := by decide
private theorem k5_8_5_3 : krawtchouk5 8 5 3 = -1056 := by decide
private theorem k5_8_5_4 : krawtchouk5 8 5 4 = 144 := by decide
private theorem k5_8_5_5 : krawtchouk5 8 5 5 = 219 := by decide
private theorem k5_8_5_6 : krawtchouk5 8 5 6 = -206 := by decide
private theorem k5_8_5_7 : krawtchouk5 8 5 7 = 119 := by decide
private theorem k5_8_5_8 : krawtchouk5 8 5 8 = -56 := by decide
private theorem k5_8_7_0 : krawtchouk5 8 7 0 = 131072 := by decide
private theorem k5_8_7_4 : krawtchouk5 8 7 4 = -768 := by decide
private theorem k5_8_7_5 : krawtchouk5 8 7 5 = 272 := by decide
private theorem k5_8_7_6 : krawtchouk5 8 7 6 = -88 := by decide
private theorem k5_8_7_7 : krawtchouk5 8 7 7 = 27 := by decide
private theorem k5_8_7_8 : krawtchouk5 8 7 8 = -8 := by decide
private theorem k5_8_8_0 : krawtchouk5 8 8 0 = 65536 := by decide
private theorem k5_8_8_3 : krawtchouk5 8 8 3 = -1024 := by decide
private theorem k5_8_8_4 : krawtchouk5 8 8 4 = 256 := by decide
private theorem k5_8_8_5 : krawtchouk5 8 8 5 = -64 := by decide
private theorem k5_8_8_6 : krawtchouk5 8 8 6 = 16 := by decide
private theorem k5_8_8_7 : krawtchouk5 8 8 7 = -4 := by decide
private theorem k5_8_8_8 : krawtchouk5 8 8 8 = 1 := by decide
private theorem k5_9_2_0 : krawtchouk5 9 2 0 = 576 := by decide
private theorem k5_9_2_3 : krawtchouk5 9 2 3 = 171 := by decide
private theorem k5_9_2_4 : krawtchouk5 9 2 4 = 86 := by decide
private theorem k5_9_2_5 : krawtchouk5 9 2 5 = 26 := by decide
private theorem k5_9_2_6 : krawtchouk5 9 2 6 = -9 := by decide
private theorem k5_9_2_7 : krawtchouk5 9 2 7 = -19 := by decide
private theorem k5_9_2_8 : krawtchouk5 9 2 8 = -4 := by decide
private theorem k5_9_2_9 : krawtchouk5 9 2 9 = 36 := by decide
private theorem k5_9_3_0 : krawtchouk5 9 3 0 = 5376 := by decide
private theorem k5_9_3_3 : krawtchouk5 9 3 3 = 631 := by decide
private theorem k5_9_3_4 : krawtchouk5 9 3 4 = 116 := by decide
private theorem k5_9_3_5 : krawtchouk5 9 3 5 = -74 := by decide
private theorem k5_9_3_6 : krawtchouk5 9 3 6 = -64 := by decide
private theorem k5_9_3_7 : krawtchouk5 9 3 7 = 21 := by decide
private theorem k5_9_3_8 : krawtchouk5 9 3 8 = 56 := by decide
private theorem k5_9_3_9 : krawtchouk5 9 3 9 = -84 := by decide
private theorem k5_9_4_0 : krawtchouk5 9 4 0 = 32256 := by decide
private theorem k5_9_4_3 : krawtchouk5 9 4 3 = 696 := by decide
private theorem k5_9_4_4 : krawtchouk5 9 4 4 = -399 := by decide
private theorem k5_9_4_5 : krawtchouk5 9 4 5 = -219 := by decide
private theorem k5_9_4_6 : krawtchouk5 9 4 6 = 111 := by decide
private theorem k5_9_4_7 : krawtchouk5 9 4 7 = 91 := by decide
private theorem k5_9_4_8 : krawtchouk5 9 4 8 = -154 := by decide
private theorem k5_9_4_9 : krawtchouk5 9 4 9 = 126 := by decide
private theorem k5_9_5_0 : krawtchouk5 9 5 0 = 129024 := by decide
private theorem k5_9_5_3 : krawtchouk5 9 5 3 = -1776 := by decide
private theorem k5_9_5_4 : krawtchouk5 9 5 4 = -876 := by decide
private theorem k5_9_5_5 : krawtchouk5 9 5 5 = 399 := by decide
private theorem k5_9_5_6 : krawtchouk5 9 5 6 = 174 := by decide
private theorem k5_9_5_7 : krawtchouk5 9 5 7 = -301 := by decide
private theorem k5_9_5_8 : krawtchouk5 9 5 8 = 224 := by decide
private theorem k5_9_5_9 : krawtchouk5 9 5 9 = -126 := by decide
private theorem k5_9_6_0 : krawtchouk5 9 6 0 = 344064 := by decide
private theorem k5_9_6_3 : krawtchouk5 9 6 3 = -4096 := by decide
private theorem k5_9_6_4 : krawtchouk5 9 6 4 = 1184 := by decide
private theorem k5_9_6_5 : krawtchouk5 9 6 5 = 464 := by decide
private theorem k5_9_6_6 : krawtchouk5 9 6 6 = -631 := by decide
private theorem k5_9_6_7 : krawtchouk5 9 6 7 = 399 := by decide
private theorem k5_9_6_8 : krawtchouk5 9 6 8 = -196 := by decide
private theorem k5_9_6_9 : krawtchouk5 9 6 9 = 84 := by decide
private theorem k5_9_8_0 : krawtchouk5 9 8 0 = 589824 := by decide
private theorem k5_9_8_4 : krawtchouk5 9 8 4 = -2816 := by decide
private theorem k5_9_8_5 : krawtchouk5 9 8 5 = 1024 := by decide
private theorem k5_9_8_6 : krawtchouk5 9 8 6 = -336 := by decide
private theorem k5_9_8_7 : krawtchouk5 9 8 7 = 104 := by decide
private theorem k5_9_8_8 : krawtchouk5 9 8 8 = -31 := by decide
private theorem k5_9_8_9 : krawtchouk5 9 8 9 = 9 := by decide
private theorem k5_9_9_0 : krawtchouk5 9 9 0 = 262144 := by decide
private theorem k5_9_9_3 : krawtchouk5 9 9 3 = -4096 := by decide
private theorem k5_9_9_4 : krawtchouk5 9 9 4 = 1024 := by decide
private theorem k5_9_9_5 : krawtchouk5 9 9 5 = -256 := by decide
private theorem k5_9_9_6 : krawtchouk5 9 9 6 = 64 := by decide
private theorem k5_9_9_7 : krawtchouk5 9 9 7 = -16 := by decide
private theorem k5_9_9_8 : krawtchouk5 9 9 8 = 4 := by decide
private theorem k5_9_9_9 : krawtchouk5 9 9 9 = -1 := by decide
private theorem k5_10_2_0 : krawtchouk5 10 2 0 = 720 := by decide
private theorem k5_10_2_4 : krawtchouk5 10 2 4 = 150 := by decide
private theorem k5_10_2_5 : krawtchouk5 10 2 5 = 70 := by decide
private theorem k5_10_2_6 : krawtchouk5 10 2 6 = 15 := by decide
private theorem k5_10_2_7 : krawtchouk5 10 2 7 = -15 := by decide
private theorem k5_10_2_8 : krawtchouk5 10 2 8 = -20 := by decide
private theorem k5_10_2_9 : krawtchouk5 10 2 9 = 0 := by decide
private theorem k5_10_2_10 : krawtchouk5 10 2 10 = 45 := by decide
private theorem k5_10_3_0 : krawtchouk5 10 3 0 = 7680 := by decide
private theorem k5_10_3_3 : krawtchouk5 10 3 3 = 1315 := by decide
private theorem k5_10_3_4 : krawtchouk5 10 3 4 = 460 := by decide
private theorem k5_10_3_5 : krawtchouk5 10 3 5 = 30 := by decide
private theorem k5_10_3_6 : krawtchouk5 10 3 6 = -100 := by decide
private theorem k5_10_3_7 : krawtchouk5 10 3 7 = -55 := by decide
private theorem k5_10_3_8 : krawtchouk5 10 3 8 = 40 := by decide
private theorem k5_10_3_9 : krawtchouk5 10 3 9 = 60 := by decide
private theorem k5_10_3_10 : krawtchouk5 10 3 10 = -120 := by decide
private theorem k5_10_4_0 : krawtchouk5 10 4 0 = 53760 := by decide
private theorem k5_10_4_3 : krawtchouk5 10 4 3 = 3220 := by decide
private theorem k5_10_4_4 : krawtchouk5 10 4 4 = 65 := by decide
private theorem k5_10_4_5 : krawtchouk5 10 4 5 = -515 := by decide
private theorem k5_10_4_6 : krawtchouk5 10 4 6 = -145 := by decide
private theorem k5_10_4_7 : krawtchouk5 10 4 7 = 175 := by decide
private theorem k5_10_4_8 : krawtchouk5 10 4 8 = 70 := by decide
private theorem k5_10_4_9 : krawtchouk5 10 4 9 = -210 := by decide
private theorem k5_10_4_10 : krawtchouk5 10 4 10 = 210 := by decide
private theorem k5_10_5_0 : krawtchouk5 10 5 0 = 258048 := by decide
private theorem k5_10_5_3 : krawtchouk5 10 5 3 = 1008 := by decide
private theorem k5_10_5_4 : krawtchouk5 10 5 4 = -2472 := by decide
private theorem k5_10_5_5 : krawtchouk5 10 5 5 = -477 := by decide
private theorem k5_10_5_6 : krawtchouk5 10 5 6 = 618 := by decide
private theorem k5_10_5_7 : krawtchouk5 10 5 7 = 63 := by decide
private theorem k5_10_5_8 : krawtchouk5 10 5 8 = -392 := by decide
private theorem k5_10_5_9 : krawtchouk5 10 5 9 = 378 := by decide
private theorem k5_10_5_10 : krawtchouk5 10 5 10 = -252 := by decide
private theorem k5_10_6_0 : krawtchouk5 10 6 0 = 860160 := by decide
private theorem k5_10_6_3 : krawtchouk5 10 6 3 = -11200 := by decide
private theorem k5_10_6_4 : krawtchouk5 10 6 4 = -2320 := by decide
private theorem k5_10_6_5 : krawtchouk5 10 6 5 = 2060 := by decide
private theorem k5_10_6_6 : krawtchouk5 10 6 6 = 65 := by decide
private theorem k5_10_6_7 : krawtchouk5 10 6 7 = -805 := by decide
private theorem k5_10_6_8 : krawtchouk5 10 6 8 = 700 := by decide
private theorem k5_10_6_9 : krawtchouk5 10 6 9 = -420 := by decide
private theorem k5_10_6_10 : krawtchouk5 10 6 10 = 210 := by decide
private theorem k5_10_7_0 : krawtchouk5 10 7 0 = 1966080 := by decide
private theorem k5_10_7_3 : krawtchouk5 10 7 3 = -14080 := by decide
private theorem k5_10_7_4 : krawtchouk5 10 7 4 = 6400 := by decide
private theorem k5_10_7_5 : krawtchouk5 10 7 5 = 480 := by decide
private theorem k5_10_7_6 : krawtchouk5 10 7 6 = -1840 := by decide
private theorem k5_10_7_7 : krawtchouk5 10 7 7 = 1315 := by decide
private theorem k5_10_7_8 : krawtchouk5 10 7 8 = -680 := by decide
private theorem k5_10_7_9 : krawtchouk5 10 7 9 = 300 := by decide
private theorem k5_10_7_10 : krawtchouk5 10 7 10 = -120 := by decide
private theorem k5_10_9_0 : krawtchouk5 10 9 0 = 2621440 := by decide
private theorem k5_10_9_4 : krawtchouk5 10 9 4 = -10240 := by decide
private theorem k5_10_9_5 : krawtchouk5 10 9 5 = 3840 := by decide
private theorem k5_10_9_6 : krawtchouk5 10 9 6 = -1280 := by decide
private theorem k5_10_9_7 : krawtchouk5 10 9 7 = 400 := by decide
private theorem k5_10_9_8 : krawtchouk5 10 9 8 = -120 := by decide
private theorem k5_10_9_9 : krawtchouk5 10 9 9 = 35 := by decide
private theorem k5_10_9_10 : krawtchouk5 10 9 10 = -10 := by decide
private theorem k5_10_10_0 : krawtchouk5 10 10 0 = 1048576 := by decide
private theorem k5_10_10_3 : krawtchouk5 10 10 3 = -16384 := by decide
private theorem k5_10_10_4 : krawtchouk5 10 10 4 = 4096 := by decide
private theorem k5_10_10_5 : krawtchouk5 10 10 5 = -1024 := by decide
private theorem k5_10_10_6 : krawtchouk5 10 10 6 = 256 := by decide
private theorem k5_10_10_7 : krawtchouk5 10 10 7 = -64 := by decide
private theorem k5_10_10_8 : krawtchouk5 10 10 8 = 16 := by decide
private theorem k5_10_10_9 : krawtchouk5 10 10 9 = -4 := by decide
private theorem k5_10_10_10 : krawtchouk5 10 10 10 = 1 := by decide
private theorem k5_11_1_0 : krawtchouk5 11 1 0 = 44 := by decide
private theorem k5_11_1_3 : krawtchouk5 11 1 3 = 29 := by decide
private theorem k5_11_1_4 : krawtchouk5 11 1 4 = 24 := by decide
private theorem k5_11_1_5 : krawtchouk5 11 1 5 = 19 := by decide
private theorem k5_11_1_6 : krawtchouk5 11 1 6 = 14 := by decide
private theorem k5_11_1_7 : krawtchouk5 11 1 7 = 9 := by decide
private theorem k5_11_1_8 : krawtchouk5 11 1 8 = 4 := by decide
private theorem k5_11_1_9 : krawtchouk5 11 1 9 = -1 := by decide
private theorem k5_11_1_10 : krawtchouk5 11 1 10 = -6 := by decide
private theorem k5_11_1_11 : krawtchouk5 11 1 11 = -11 := by decide
private theorem k5_11_2_0 : krawtchouk5 11 2 0 = 880 := by decide
private theorem k5_11_2_5 : krawtchouk5 11 2 5 = 130 := by decide
private theorem k5_11_2_6 : krawtchouk5 11 2 6 = 55 := by decide
private theorem k5_11_2_7 : krawtchouk5 11 2 7 = 5 := by decide
private theorem k5_11_2_8 : krawtchouk5 11 2 8 = -20 := by decide
private theorem k5_11_2_9 : krawtchouk5 11 2 9 = -20 := by decide
private theorem k5_11_2_10 : krawtchouk5 11 2 10 = 5 := by decide
private theorem k5_11_2_11 : krawtchouk5 11 2 11 = 55 := by decide
private theorem k5_11_3_0 : krawtchouk5 11 3 0 = 10560 := by decide
private theorem k5_11_3_3 : krawtchouk5 11 3 3 = 2335 := by decide
private theorem k5_11_3_4 : krawtchouk5 11 3 4 = 1060 := by decide
private theorem k5_11_3_5 : krawtchouk5 11 3 5 = 310 := by decide
private theorem k5_11_3_6 : krawtchouk5 11 3 6 = -40 := by decide
private theorem k5_11_3_7 : krawtchouk5 11 3 7 = -115 := by decide
private theorem k5_11_3_8 : krawtchouk5 11 3 8 = -40 := by decide
private theorem k5_11_3_9 : krawtchouk5 11 3 9 = 60 := by decide
private theorem k5_11_3_10 : krawtchouk5 11 3 10 = 60 := by decide
private theorem k5_11_3_11 : krawtchouk5 11 3 11 = -165 := by decide
private theorem k5_11_4_0 : krawtchouk5 11 4 0 = 84480 := by decide
private theorem k5_11_4_3 : krawtchouk5 11 4 3 = 8480 := by decide
private theorem k5_11_4_4 : krawtchouk5 11 4 4 = 1905 := by decide
private theorem k5_11_4_5 : krawtchouk5 11 4 5 = -395 := by decide
private theorem k5_11_4_6 : krawtchouk5 11 4 6 = -545 := by decide
private theorem k5_11_4_7 : krawtchouk5 11 4 7 = -45 := by decide
private theorem k5_11_4_8 : krawtchouk5 11 4 8 = 230 := by decide
private theorem k5_11_4_9 : krawtchouk5 11 4 9 = 30 := by decide
private theorem k5_11_4_10 : krawtchouk5 11 4 10 = -270 := by decide
private theorem k5_11_4_11 : krawtchouk5 11 4 11 = 330 := by decide
private theorem k5_11_5_0 : krawtchouk5 11 5 0 = 473088 := by decide
private theorem k5_11_5_3 : krawtchouk5 11 5 3 = 13888 := by decide
private theorem k5_11_5_4 : krawtchouk5 11 5 4 = -2212 := by decide
private theorem k5_11_5_5 : krawtchouk5 11 5 5 = -2537 := by decide
private theorem k5_11_5_6 : krawtchouk5 11 5 6 = 38 := by decide
private theorem k5_11_5_7 : krawtchouk5 11 5 7 = 763 := by decide
private theorem k5_11_5_8 : krawtchouk5 11 5 8 = -112 := by decide
private theorem k5_11_5_9 : krawtchouk5 11 5 9 = -462 := by decide
private theorem k5_11_5_10 : krawtchouk5 11 5 10 = 588 := by decide
private theorem k5_11_5_11 : krawtchouk5 11 5 11 = -462 := by decide
private theorem k5_11_6_0 : krawtchouk5 11 6 0 = 1892352 := by decide
private theorem k5_11_6_3 : krawtchouk5 11 6 3 = -7168 := by decide
private theorem k5_11_6_4 : krawtchouk5 11 6 4 = -12208 := by decide
private theorem k5_11_6_5 : krawtchouk5 11 6 5 = 152 := by decide
private theorem k5_11_6_6 : krawtchouk5 11 6 6 = 2537 := by decide
private theorem k5_11_6_7 : krawtchouk5 11 6 7 = -553 := by decide
private theorem k5_11_6_8 : krawtchouk5 11 6 8 = -868 := by decide
private theorem k5_11_6_9 : krawtchouk5 11 6 9 = 1092 := by decide
private theorem k5_11_6_10 : krawtchouk5 11 6 10 = -798 := by decide
private theorem k5_11_6_11 : krawtchouk5 11 6 11 = 462 := by decide
private theorem k5_11_7_0 : krawtchouk5 11 7 0 = 5406720 := by decide
private theorem k5_11_7_3 : krawtchouk5 11 7 3 = -58880 := by decide
private theorem k5_11_7_4 : krawtchouk5 11 7 4 = -2880 := by decide
private theorem k5_11_7_5 : krawtchouk5 11 7 5 = 8720 := by decide
private theorem k5_11_7_6 : krawtchouk5 11 7 6 = -1580 := by decide
private theorem k5_11_7_7 : krawtchouk5 11 7 7 = -1905 := by decide
private theorem k5_11_7_8 : krawtchouk5 11 7 8 = 2120 := by decide
private theorem k5_11_7_9 : krawtchouk5 11 7 9 = -1380 := by decide
private theorem k5_11_7_10 : krawtchouk5 11 7 10 = 720 := by decide
private theorem k5_11_7_11 : krawtchouk5 11 7 11 = -330 := by decide
private theorem k5_11_8_0 : krawtchouk5 11 8 0 = 10813440 := by decide
private theorem k5_11_8_3 : krawtchouk5 11 8 3 = -40960 := by decide
private theorem k5_11_8_4 : krawtchouk5 11 8 4 = 29440 := by decide
private theorem k5_11_8_5 : krawtchouk5 11 8 5 = -2560 := by decide
private theorem k5_11_8_6 : krawtchouk5 11 8 6 = -4960 := by decide
private theorem k5_11_8_7 : krawtchouk5 11 8 7 = 4240 := by decide
private theorem k5_11_8_8 : krawtchouk5 11 8 8 = -2335 := by decide
private theorem k5_11_8_9 : krawtchouk5 11 8 9 = 1065 := by decide
private theorem k5_11_8_10 : krawtchouk5 11 8 10 = -435 := by decide
private theorem k5_11_8_11 : krawtchouk5 11 8 11 = 165 := by decide
private theorem k5_11_9_0 : krawtchouk5 11 9 0 = 14417920 := by decide
private theorem k5_11_9_5 : krawtchouk5 11 9 5 = -14080 := by decide
private theorem k5_11_9_6 : krawtchouk5 11 9 6 = 8320 := by decide
private theorem k5_11_9_7 : krawtchouk5 11 9 7 = -3680 := by decide
private theorem k5_11_9_8 : krawtchouk5 11 9 8 = 1420 := by decide
private theorem k5_11_9_9 : krawtchouk5 11 9 9 = -505 := by decide
private theorem k5_11_9_10 : krawtchouk5 11 9 10 = 170 := by decide
private theorem k5_11_9_11 : krawtchouk5 11 9 11 = -55 := by decide
private theorem k5_11_10_0 : krawtchouk5 11 10 0 = 11534336 := by decide
private theorem k5_11_10_4 : krawtchouk5 11 10 4 = -36864 := by decide
private theorem k5_11_10_5 : krawtchouk5 11 10 5 = 14336 := by decide
private theorem k5_11_10_6 : krawtchouk5 11 10 6 = -4864 := by decide
private theorem k5_11_10_7 : krawtchouk5 11 10 7 = 1536 := by decide
private theorem k5_11_10_8 : krawtchouk5 11 10 8 = -464 := by decide
private theorem k5_11_10_9 : krawtchouk5 11 10 9 = 136 := by decide
private theorem k5_11_10_10 : krawtchouk5 11 10 10 = -39 := by decide
private theorem k5_11_10_11 : krawtchouk5 11 10 11 = 11 := by decide
private theorem k5_11_11_0 : krawtchouk5 11 11 0 = 4194304 := by decide
private theorem k5_11_11_3 : krawtchouk5 11 11 3 = -65536 := by decide
private theorem k5_11_11_4 : krawtchouk5 11 11 4 = 16384 := by decide
private theorem k5_11_11_5 : krawtchouk5 11 11 5 = -4096 := by decide
private theorem k5_11_11_6 : krawtchouk5 11 11 6 = 1024 := by decide
private theorem k5_11_11_7 : krawtchouk5 11 11 7 = -256 := by decide
private theorem k5_11_11_8 : krawtchouk5 11 11 8 = 64 := by decide
private theorem k5_11_11_9 : krawtchouk5 11 11 9 = -16 := by decide
private theorem k5_11_11_10 : krawtchouk5 11 11 10 = 4 := by decide
private theorem k5_11_11_11 : krawtchouk5 11 11 11 = -1 := by decide

/-! ## Part III: All 8 Ternary Code Record-Breaking Farkas Refutations -/

def Yk_q3_n9_d3_M921 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 : Int) : Int :=
  921 * (krawtchouk3 9 k 0 * S + krawtchouk3 9 k 3 * X3 + krawtchouk3 9 k 4 * X4 + krawtchouk3 9 k 5 * X5 + krawtchouk3 9 k 6 * X6 + krawtchouk3 9 k 7 * X7 + krawtchouk3 9 k 8 * X8 + krawtchouk3 9 k 9 * X9)
theorem rho_check_q3_n9_d3_M921_2 : (921 % 243) * (243 - (921 % 243)) = 9792 := by decide
theorem rho_check_q3_n9_d3_M921_3 : (921 % 81) * (81 - (921 % 81)) = 1530 := by decide
theorem rho_check_q3_n9_d3_M921_4 : (921 % 9) * (9 - (921 % 9)) = 18 := by decide
theorem rho_check_q3_n9_d3_M921_5 : (921 % 9) * (9 - (921 % 9)) = 18 := by decide
theorem rho_check_q3_n9_d3_M921_6 : (921 % 9) * (9 - (921 % 9)) = 18 := by decide
theorem rho_check_q3_n9_d3_M921_7 : (921 % 27) * (27 - (921 % 27)) = 72 := by decide
/-- Record refutation: A_3(9, 3) <= 920 (Brouwer 937 -> 920, excluding M = 921, 7 active cuts). -/
theorem ternary_A3_9_3_M921_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (_hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 = 920 * S)
    (hC1 : Yk_q3_n9_d3_M921 8 S X3 X4 X5 X6 X7 X8 X9 >= 0)
    (hC2 : 243 * 921 * (126 * S + 6 * X3 + X4) >= 126 * (921 * 921 + 9792) * S)
    (hC3 : 280 * Yk_q3_n9_d3_M921 2 S X3 X4 X5 X6 X7 X8 X9 + 60 * Yk_q3_n9_d3_M921 3 S X3 X4 X5 X6 X7 X8 X9 + 30 * Yk_q3_n9_d3_M921 4 S X3 X4 X5 X6 X7 X8 X9 + 5 * Yk_q3_n9_d3_M921 5 S X3 X4 X5 X6 X7 X8 X9 >= 3084480 * S)
    (hC4 : Yk_q3_n9_d3_M921 3 S X3 X4 X5 X6 X7 X8 X9 >= 1512 * S)
    (hC5 : 8 * Yk_q3_n9_d3_M921 4 S X3 X4 X5 X6 X7 X8 X9 + 7 * Yk_q3_n9_d3_M921 8 S X3 X4 X5 X6 X7 X8 X9 >= 72576 * S)
    (hC6 : 8 * Yk_q3_n9_d3_M921 4 S X3 X4 X5 X6 X7 X8 X9 + 4 * Yk_q3_n9_d3_M921 5 S X3 X4 X5 X6 X7 X8 X9 + 63 * Yk_q3_n9_d3_M921 9 S X3 X4 X5 X6 X7 X8 X9 >= 145152 * S)
    (hC7 : 4 * Yk_q3_n9_d3_M921 3 S X3 X4 X5 X6 X7 X8 X9 + Yk_q3_n9_d3_M921 4 S X3 X4 X5 X6 X7 X8 X9 + Yk_q3_n9_d3_M921 5 S X3 X4 X5 X6 X7 X8 X9 >= 24192 * S)
    : False := by
  simp only [Yk_q3_n9_d3_M921, k3_9_2_0, k3_9_2_3, k3_9_2_4, k3_9_2_5, k3_9_2_6, k3_9_2_7, k3_9_2_8, k3_9_2_9, k3_9_3_0, k3_9_3_3, k3_9_3_4, k3_9_3_5, k3_9_3_6, k3_9_3_7, k3_9_3_8, k3_9_3_9, k3_9_4_0, k3_9_4_3, k3_9_4_4, k3_9_4_5, k3_9_4_6, k3_9_4_7, k3_9_4_8, k3_9_4_9, k3_9_5_0, k3_9_5_3, k3_9_5_4, k3_9_5_5, k3_9_5_6, k3_9_5_7, k3_9_5_8, k3_9_5_9, k3_9_8_0, k3_9_8_3, k3_9_8_4, k3_9_8_5, k3_9_8_6, k3_9_8_7, k3_9_8_8, k3_9_8_9, k3_9_9_0, k3_9_9_3, k3_9_9_4, k3_9_9_5, k3_9_9_6, k3_9_9_7, k3_9_9_8, k3_9_9_9] at hC1 hC3 hC4 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 386280) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 228672) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 9528) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 50816) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 97265) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 50816) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 587560) (Int.sub_nonpos_of_le hC7)
  have heq : 5897037744 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 - 920 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 heq
  omega

def Yk_q3_n10_d3_M2747 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 : Int) : Int :=
  2747 * (krawtchouk3 10 k 0 * S + krawtchouk3 10 k 3 * X3 + krawtchouk3 10 k 4 * X4 + krawtchouk3 10 k 5 * X5 + krawtchouk3 10 k 6 * X6 + krawtchouk3 10 k 7 * X7 + krawtchouk3 10 k 8 * X8 + krawtchouk3 10 k 9 * X9 + krawtchouk3 10 k 10 * X10)
theorem floor_check_q3_n10_d3_M2747_1 : 16 * choose 10 4 = 3360 := by decide
theorem floor_check_q3_n10_d3_M2747_2 : 512 * choose 10 9 = 5120 := by decide
theorem floor_check_q3_n10_d3_M2747_3 : 1024 * choose 10 10 = 1024 := by decide
theorem cap_check_q3_n10_d3_M2747_4 : 3^1 * (2 * 920 * 920 + 907 * 907) - 2747 * 2747 = 338 := by decide
theorem rho_check_q3_n10_d3_M2747_5 : (2747 % 729) * (729 - (2747 % 729)) = 94640 := by decide
theorem rho_check_q3_n10_d3_M2747_6 : (2747 % 9) * (9 - (2747 % 9)) = 14 := by decide
theorem rho_check_q3_n10_d3_M2747_7 : (2747 % 9) * (9 - (2747 % 9)) = 14 := by decide
theorem rho_check_q3_n10_d3_M2747_8 : (2747 % 243) * (243 - (2747 % 243)) = 12506 := by decide
/-- Record refutation: A_3(10, 3) <= 2746 (Brouwer 2808 -> 2746, excluding M = 2747, 8 active cuts). -/
theorem ternary_A3_10_3_M2747_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (_hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 = 2746 * S)
    (hC1 : Yk_q3_n10_d3_M2747 4 S X3 X4 X5 X6 X7 X8 X9 X10 >= 3360 * S)
    (hC2 : Yk_q3_n10_d3_M2747 9 S X3 X4 X5 X6 X7 X8 X9 X10 >= 5120 * S)
    (hC3 : Yk_q3_n10_d3_M2747 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 1024 * S)
    (hC4 : Yk_q3_n10_d3_M2747 1 S X3 X4 X5 X6 X7 X8 X9 X10 <= 3380 * S)
    (hC5 : 729 * 2747 * (210 * S + 7 * X3 + X4) >= 210 * (2747 * 2747 + 94640) * S)
    (hC6 : Yk_q3_n10_d3_M2747 3 S X3 X4 X5 X6 X7 X8 X9 X10 >= 1680 * S)
    (hC7 : 48 * Yk_q3_n10_d3_M2747 4 S X3 X4 X5 X6 X7 X8 X9 X10 + 20 * Yk_q3_n10_d3_M2747 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 63 * Yk_q3_n10_d3_M2747 9 S X3 X4 X5 X6 X7 X8 X9 X10 >= 1128960 * S)
    (hC8 : 16 * Yk_q3_n10_d3_M2747 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 8 * Yk_q3_n10_d3_M2747 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 14 * Yk_q3_n10_d3_M2747 8 S X3 X4 X5 X6 X7 X8 X9 X10 + 7 * Yk_q3_n10_d3_M2747 9 S X3 X4 X5 X6 X7 X8 X9 X10 >= 22410752 * S)
    : False := by
  simp only [Yk_q3_n10_d3_M2747, k3_10_10_0, k3_10_10_10, k3_10_10_3, k3_10_10_4, k3_10_10_5, k3_10_10_6, k3_10_10_7, k3_10_10_8, k3_10_10_9, k3_10_1_0, k3_10_1_10, k3_10_1_3, k3_10_1_4, k3_10_1_5, k3_10_1_6, k3_10_1_7, k3_10_1_8, k3_10_1_9, k3_10_3_0, k3_10_3_10, k3_10_3_3, k3_10_3_4, k3_10_3_5, k3_10_3_6, k3_10_3_7, k3_10_3_8, k3_10_3_9, k3_10_4_0, k3_10_4_10, k3_10_4_3, k3_10_4_4, k3_10_4_5, k3_10_4_6, k3_10_4_7, k3_10_4_8, k3_10_4_9, k3_10_5_0, k3_10_5_10, k3_10_5_3, k3_10_5_4, k3_10_5_5, k3_10_5_6, k3_10_5_7, k3_10_5_8, k3_10_5_9, k3_10_6_0, k3_10_6_10, k3_10_6_3, k3_10_6_4, k3_10_6_5, k3_10_6_6, k3_10_6_7, k3_10_6_8, k3_10_6_9, k3_10_8_0, k3_10_8_10, k3_10_8_3, k3_10_8_4, k3_10_8_5, k3_10_8_6, k3_10_8_7, k3_10_8_8, k3_10_8_9, k3_10_9_0, k3_10_9_10, k3_10_9_3, k3_10_9_4, k3_10_9_5, k3_10_9_6, k3_10_9_7, k3_10_9_8, k3_10_9_9] at hC1 hC2 hC3 hC4 hC6 hC7 hC8
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3344724) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1582959) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 23560320) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 22824060) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 911560) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 8835120) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 120960) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 192830) (Int.sub_nonpos_of_le hC8)
  have heq : 181400342600 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 - 2746 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 heq
  omega

def Yk_q3_n11_d3_M6989 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 X11 : Int) : Int :=
  6989 * (krawtchouk3 11 k 0 * S + krawtchouk3 11 k 3 * X3 + krawtchouk3 11 k 4 * X4 + krawtchouk3 11 k 5 * X5 + krawtchouk3 11 k 6 * X6 + krawtchouk3 11 k 7 * X7 + krawtchouk3 11 k 8 * X8 + krawtchouk3 11 k 9 * X9 + krawtchouk3 11 k 10 * X10 + krawtchouk3 11 k 11 * X11)
theorem floor_check_q3_n11_d3_M6989_1 : 1024 * choose 11 10 = 11264 := by decide
theorem floor_check_q3_n11_d3_M6989_2 : 2048 * choose 11 11 = 2048 := by decide
theorem rho_check_q3_n11_d3_M6989_3 : (6989 % 729) * (729 - (6989 % 729)) = 128828 := by decide
theorem rho_check_q3_n11_d3_M6989_4 : (6989 % 243) * (243 - (6989 % 243)) = 10730 := by decide
theorem rho_check_q3_n11_d3_M6989_5 : (6989 % 243) * (243 - (6989 % 243)) = 10730 := by decide
theorem rho_check_q3_n11_d3_M6989_6 : (6989 % 9) * (9 - (6989 % 9)) = 20 := by decide
theorem rho_check_q3_n11_d3_M6989_7 : (6989 % 9) * (9 - (6989 % 9)) = 20 := by decide
theorem rho_check_q3_n11_d3_M6989_8 : (6989 % 9) * (9 - (6989 % 9)) = 20 := by decide
theorem rho_check_q3_n11_d3_M6989_9 : (6989 % 243) * (243 - (6989 % 243)) = 10730 := by decide
/-- Record refutation: A_3(11, 3) <= 6988 (Brouwer 7029 -> 6988, excluding M = 6989, 9 active cuts). -/
theorem ternary_A3_11_3_M6989_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 X11 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (_hX11 : X11 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 = 6988 * S)
    (hC1 : Yk_q3_n11_d3_M6989 10 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 11264 * S)
    (hC2 : Yk_q3_n11_d3_M6989 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 2048 * S)
    (hC3 : 729 * 6989 * (462 * S + 28 * X3 + 7 * X4 + X5) >= 462 * (6989 * 6989 + 128828) * S)
    (hC4 : 2016 * Yk_q3_n11_d3_M6989 2 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 448 * Yk_q3_n11_d3_M6989 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 252 * Yk_q3_n11_d3_M6989 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 60 * Yk_q3_n11_d3_M6989 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 11 * Yk_q3_n11_d3_M6989 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 158632320 * S)
    (hC5 : 8 * Yk_q3_n11_d3_M6989 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 7 * Yk_q3_n11_d3_M6989 9 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 19228160 * S)
    (hC6 : 14 * Yk_q3_n11_d3_M6989 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 5 * Yk_q3_n11_d3_M6989 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 369600 * S)
    (hC7 : 16 * Yk_q3_n11_d3_M6989 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 21 * Yk_q3_n11_d3_M6989 10 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 1182720 * S)
    (hC8 : 128 * Yk_q3_n11_d3_M6989 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 45 * Yk_q3_n11_d3_M6989 10 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 1689600 * S)
    (hC9 : 21 * Yk_q3_n11_d3_M6989 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 5 * Yk_q3_n11_d3_M6989 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 7 * Yk_q3_n11_d3_M6989 9 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 16524200 * S)
    : False := by
  simp only [Yk_q3_n11_d3_M6989, k3_11_10_0, k3_11_10_10, k3_11_10_11, k3_11_10_3, k3_11_10_4, k3_11_10_5, k3_11_10_6, k3_11_10_7, k3_11_10_8, k3_11_10_9, k3_11_11_0, k3_11_11_10, k3_11_11_11, k3_11_11_3, k3_11_11_4, k3_11_11_5, k3_11_11_6, k3_11_11_7, k3_11_11_8, k3_11_11_9, k3_11_2_0, k3_11_2_10, k3_11_2_11, k3_11_2_3, k3_11_2_4, k3_11_2_5, k3_11_2_6, k3_11_2_7, k3_11_2_8, k3_11_2_9, k3_11_3_0, k3_11_3_10, k3_11_3_11, k3_11_3_3, k3_11_3_4, k3_11_3_5, k3_11_3_6, k3_11_3_7, k3_11_3_8, k3_11_3_9, k3_11_4_0, k3_11_4_10, k3_11_4_11, k3_11_4_3, k3_11_4_4, k3_11_4_5, k3_11_4_6, k3_11_4_7, k3_11_4_8, k3_11_4_9, k3_11_5_0, k3_11_5_10, k3_11_5_11, k3_11_5_3, k3_11_5_4, k3_11_5_5, k3_11_5_6, k3_11_5_7, k3_11_5_8, k3_11_5_9, k3_11_6_0, k3_11_6_10, k3_11_6_11, k3_11_6_3, k3_11_6_4, k3_11_6_5, k3_11_6_6, k3_11_6_7, k3_11_6_8, k3_11_6_9, k3_11_9_0, k3_11_9_10, k3_11_9_11, k3_11_9_3, k3_11_9_4, k3_11_9_5, k3_11_9_6, k3_11_9_7, k3_11_9_8, k3_11_9_9] at hC1 hC2 hC4 hC5 hC6 hC7 hC8 hC9
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 132872403806070048000) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1112407764664418441856) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 15450107842561367248) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 413842174354322337) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 10989758377584814464) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 48833376573810035766) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 12156621027595664256) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3734254575063387648) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 15496095781133106048) (Int.sub_nonpos_of_le hC9)
  have heq : 13607513802295396119679734 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 - 6988 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 heq
  omega

def Yk_q3_n14_d3_M153420 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 : Int) : Int :=
  153420 * (krawtchouk3 14 k 0 * S + krawtchouk3 14 k 3 * X3 + krawtchouk3 14 k 4 * X4 + krawtchouk3 14 k 5 * X5 + krawtchouk3 14 k 6 * X6 + krawtchouk3 14 k 7 * X7 + krawtchouk3 14 k 8 * X8 + krawtchouk3 14 k 9 * X9 + krawtchouk3 14 k 10 * X10 + krawtchouk3 14 k 11 * X11 + krawtchouk3 14 k 12 * X12 + krawtchouk3 14 k 13 * X13 + krawtchouk3 14 k 14 * X14)
theorem rho_check_q3_n14_d3_M153420_2 : (153420 % 6561) * (6561 - (153420 % 6561)) = 10178748 := by decide
theorem rho_check_q3_n14_d3_M153420_3 : (153420 % 9) * (9 - (153420 % 9)) = 18 := by decide
theorem rho_check_q3_n14_d3_M153420_4 : (153420 % 27) * (27 - (153420 % 27)) = 126 := by decide
theorem rho_check_q3_n14_d3_M153420_5 : (153420 % 729) * (729 - (153420 % 729)) = 131670 := by decide
theorem rho_check_q3_n14_d3_M153420_6 : (153420 % 27) * (27 - (153420 % 27)) = 126 := by decide
theorem rho_check_q3_n14_d3_M153420_7 : (153420 % 27) * (27 - (153420 % 27)) = 126 := by decide
theorem rho_check_q3_n14_d3_M153420_8 : (153420 % 243) * (243 - (153420 % 243)) = 13572 := by decide
theorem rho_check_q3_n14_d3_M153420_9 : (153420 % 27) * (27 - (153420 % 27)) = 126 := by decide
theorem rho_check_q3_n14_d3_M153420_10 : (153420 % 81) * (81 - (153420 % 81)) = 450 := by decide
theorem rho_check_q3_n14_d3_M153420_11 : (153420 % 27) * (27 - (153420 % 27)) = 126 := by decide
theorem rho_check_q3_n14_d3_M153420_12 : (153420 % 243) * (243 - (153420 % 243)) = 13572 := by decide
/-- Record refutation: A_3(14, 3) <= 153419 (Brouwer 153527 -> 153419, excluding M = 153420, 12 active cuts). -/
theorem ternary_A3_14_3_M153420_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0) (hX12 : X12 >= 0) (hX13 : X13 >= 0) (hX14 : X14 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 + X13 + X14 = 153419 * S)
    (hC1 : Yk_q3_n14_d3_M153420 13 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 0)
    (hC2 : 6561 * 153420 * (3003 * S + 165 * X3 + 45 * X4 + 9 * X5 + X6) >= 3003 * (153420 * 153420 + 10178748) * S)
    (hC3 : 16 * Yk_q3_n14_d3_M153420 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 429 * Yk_q3_n14_d3_M153420 14 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 31629312 * S)
    (hC4 : 1536 * Yk_q3_n14_d3_M153420 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 224 * Yk_q3_n14_d3_M153420 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 64 * Yk_q3_n14_d3_M153420 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 198 * Yk_q3_n14_d3_M153420 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 528 * Yk_q3_n14_d3_M153420 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 429 * Yk_q3_n14_d3_M153420 13 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 3099672576 * S)
    (hC5 : 84480 * Yk_q3_n14_d3_M153420 2 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 11616 * Yk_q3_n14_d3_M153420 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 5760 * Yk_q3_n14_d3_M153420 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 2640 * Yk_q3_n14_d3_M153420 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 1760 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 735 * Yk_q3_n14_d3_M153420 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 172 * Yk_q3_n14_d3_M153420 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 202447365120 * S)
    (hC6 : 48 * Yk_q3_n14_d3_M153420 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 8 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 21 * Yk_q3_n14_d3_M153420 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 8 * Yk_q3_n14_d3_M153420 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 96864768 * S)
    (hC7 : 128 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 224 * Yk_q3_n14_d3_M153420 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 198 * Yk_q3_n14_d3_M153420 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 429 * Yk_q3_n14_d3_M153420 13 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 1549836288 * S)
    (hC8 : 2112 * Yk_q3_n14_d3_M153420 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 3456 * Yk_q3_n14_d3_M153420 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 1152 * Yk_q3_n14_d3_M153420 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 464 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 189 * Yk_q3_n14_d3_M153420 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 84 * Yk_q3_n14_d3_M153420 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 20867438592 * S)
    (hC9 : 128 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 224 * Yk_q3_n14_d3_M153420 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 198 * Yk_q3_n14_d3_M153420 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 3003 * Yk_q3_n14_d3_M153420 14 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 1549836288 * S)
    (hC10 : 768 * Yk_q3_n14_d3_M153420 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 640 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 416 * Yk_q3_n14_d3_M153420 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 330 * Yk_q3_n14_d3_M153420 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 528 * Yk_q3_n14_d3_M153420 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 3003 * Yk_q3_n14_d3_M153420 14 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 5535129600 * S)
    (hC11 : 40 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 33 * Yk_q3_n14_d3_M153420 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 96864768 * S)
    (hC12 : 2640 * Yk_q3_n14_d3_M153420 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 864 * Yk_q3_n14_d3_M153420 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 720 * Yk_q3_n14_d3_M153420 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 280 * Yk_q3_n14_d3_M153420 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 63 * Yk_q3_n14_d3_M153420 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 + 48 * Yk_q3_n14_d3_M153420 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 >= 10433719296 * S)
    : False := by
  simp only [Yk_q3_n14_d3_M153420, k3_14_11_0, k3_14_11_10, k3_14_11_11, k3_14_11_12, k3_14_11_13, k3_14_11_14, k3_14_11_3, k3_14_11_4, k3_14_11_5, k3_14_11_6, k3_14_11_7, k3_14_11_8, k3_14_11_9, k3_14_12_0, k3_14_12_10, k3_14_12_11, k3_14_12_12, k3_14_12_13, k3_14_12_14, k3_14_12_3, k3_14_12_4, k3_14_12_5, k3_14_12_6, k3_14_12_7, k3_14_12_8, k3_14_12_9, k3_14_13_0, k3_14_13_10, k3_14_13_11, k3_14_13_12, k3_14_13_13, k3_14_13_14, k3_14_13_3, k3_14_13_4, k3_14_13_5, k3_14_13_6, k3_14_13_7, k3_14_13_8, k3_14_13_9, k3_14_14_0, k3_14_14_10, k3_14_14_11, k3_14_14_12, k3_14_14_13, k3_14_14_14, k3_14_14_3, k3_14_14_4, k3_14_14_5, k3_14_14_6, k3_14_14_7, k3_14_14_8, k3_14_14_9, k3_14_2_0, k3_14_2_10, k3_14_2_11, k3_14_2_12, k3_14_2_13, k3_14_2_14, k3_14_2_3, k3_14_2_4, k3_14_2_5, k3_14_2_6, k3_14_2_7, k3_14_2_8, k3_14_2_9, k3_14_3_0, k3_14_3_10, k3_14_3_11, k3_14_3_12, k3_14_3_13, k3_14_3_14, k3_14_3_3, k3_14_3_4, k3_14_3_5, k3_14_3_6, k3_14_3_7, k3_14_3_8, k3_14_3_9, k3_14_4_0, k3_14_4_10, k3_14_4_11, k3_14_4_12, k3_14_4_13, k3_14_4_14, k3_14_4_3, k3_14_4_4, k3_14_4_5, k3_14_4_6, k3_14_4_7, k3_14_4_8, k3_14_4_9, k3_14_5_0, k3_14_5_10, k3_14_5_11, k3_14_5_12, k3_14_5_13, k3_14_5_14, k3_14_5_3, k3_14_5_4, k3_14_5_5, k3_14_5_6, k3_14_5_7, k3_14_5_8, k3_14_5_9, k3_14_6_0, k3_14_6_10, k3_14_6_11, k3_14_6_12, k3_14_6_13, k3_14_6_14, k3_14_6_3, k3_14_6_4, k3_14_6_5, k3_14_6_6, k3_14_6_7, k3_14_6_8, k3_14_6_9, k3_14_7_0, k3_14_7_10, k3_14_7_11, k3_14_7_12, k3_14_7_13, k3_14_7_14, k3_14_7_3, k3_14_7_4, k3_14_7_5, k3_14_7_6, k3_14_7_7, k3_14_7_8, k3_14_7_9, k3_14_8_0, k3_14_8_10, k3_14_8_11, k3_14_8_12, k3_14_8_13, k3_14_8_14, k3_14_8_3, k3_14_8_4, k3_14_8_5, k3_14_8_6, k3_14_8_7, k3_14_8_8, k3_14_8_9] at hC1 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10 hC11 hC12
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 6512143413813087395894162318312521948661479214176675487922163268400) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 35064382657041271018543451567724231652520044546614120267812502400) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 25907370419645771161551655556873075350366224446007467156339198496) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1950281646890919837360701827735829068140126611269483516734923850) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 170451860596073346590238402266574398799123535216976269453287475) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 68014977242237447422235720461703338226600050556110752272628888400) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 6246151980726798908824851063285214884024185107454894681510653200) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 4046709786541573328285565734713231864224668079716863912361564400) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1717727011877314780048364635683542788388684307507092039498654550) (Int.sub_nonpos_of_le hC9)
  have hm10 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 146995096024930892457818820411770720917094691448041436726916160) (Int.sub_nonpos_of_le hC10)
  have hm11 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 108082868221699371108215348791484439031825602725752290780354534000) (Int.sub_nonpos_of_le hC11)
  have hm12 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3171622111860110925958196455091232377455346672683547726598390000) (Int.sub_nonpos_of_le hC12)
  have heq : 4615679409534133070632234611092556407437885580137792524993755188314577920 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 + X13 + X14 - 153419 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10 hC11 hC12 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) hm10) hm11) hm12) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 heq
  omega

def Yk_q3_n15_d3_M434677 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 : Int) : Int :=
  434677 * (krawtchouk3 15 k 0 * S + krawtchouk3 15 k 3 * X3 + krawtchouk3 15 k 4 * X4 + krawtchouk3 15 k 5 * X5 + krawtchouk3 15 k 6 * X6 + krawtchouk3 15 k 7 * X7 + krawtchouk3 15 k 8 * X8 + krawtchouk3 15 k 9 * X9 + krawtchouk3 15 k 10 * X10 + krawtchouk3 15 k 11 * X11 + krawtchouk3 15 k 12 * X12 + krawtchouk3 15 k 13 * X13 + krawtchouk3 15 k 14 * X14 + krawtchouk3 15 k 15 * X15)
theorem rho_check_q3_n15_d3_M434677_1 : (434677 % 19683) * (19683 - (434677 % 19683)) = 29770832 := by decide
theorem rho_check_q3_n15_d3_M434677_2 : (434677 % 729) * (729 - (434677 % 729)) = 103448 := by decide
theorem rho_check_q3_n15_d3_M434677_3 : (434677 % 9) * (9 - (434677 % 9)) = 20 := by decide
theorem rho_check_q3_n15_d3_M434677_4 : (434677 % 27) * (27 - (434677 % 27)) = 92 := by decide
theorem rho_check_q3_n15_d3_M434677_5 : (434677 % 243) * (243 - (434677 % 243)) = 9650 := by decide
theorem rho_check_q3_n15_d3_M434677_6 : (434677 % 729) * (729 - (434677 % 729)) = 103448 := by decide
theorem rho_check_q3_n15_d3_M434677_7 : (434677 % 9) * (9 - (434677 % 9)) = 20 := by decide
theorem rho_check_q3_n15_d3_M434677_8 : (434677 % 9) * (9 - (434677 % 9)) = 20 := by decide
theorem rho_check_q3_n15_d3_M434677_9 : (434677 % 81) * (81 - (434677 % 81)) = 1550 := by decide
theorem rho_check_q3_n15_d3_M434677_10 : (434677 % 9) * (9 - (434677 % 9)) = 20 := by decide
theorem rho_check_q3_n15_d3_M434677_11 : (434677 % 27) * (27 - (434677 % 27)) = 92 := by decide
theorem rho_check_q3_n15_d3_M434677_12 : (434677 % 9) * (9 - (434677 % 9)) = 20 := by decide
theorem rho_check_q3_n15_d3_M434677_13 : (434677 % 2187) * (2187 - (434677 % 2187)) = 884936 := by decide
/-- Record refutation: A_3(15, 3) <= 434676 (Brouwer 434815 -> 434676, excluding M = 434677, 13 active cuts). -/
theorem ternary_A3_15_3_M434677_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0) (hX12 : X12 >= 0) (hX13 : X13 >= 0) (_hX14 : X14 >= 0) (hX15 : X15 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 + X13 + X14 + X15 = 434676 * S)
    (hC1 : 19683 * 434677 * (5005 * S + 220 * X3 + 55 * X4 + 10 * X5 + X6) >= 5005 * (434677 * 434677 + 29770832) * S)
    (hC2 : 192 * Yk_q3_n15_d3_M434677 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 40 * Yk_q3_n15_d3_M434677 9 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 3 * Yk_q3_n15_d3_M434677 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 24099246080 * S)
    (hC3 : 128 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 64 * Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 6435 * Yk_q3_n15_d3_M434677 15 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 1054310400 * S)
    (hC4 : 56 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 56 * Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 33 * Yk_q3_n15_d3_M434677 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 707266560 * S)
    (hC5 : 2112 * Yk_q3_n15_d3_M434677 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 960 * Yk_q3_n15_d3_M434677 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 96 * Yk_q3_n15_d3_M434677 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 112 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 28 * Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + Yk_q3_n15_d3_M434677 9 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 12364352000 * S)
    (hC6 : 15840 * Yk_q3_n15_d3_M434677 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 7392 * Yk_q3_n15_d3_M434677 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 2760 * Yk_q3_n15_d3_M434677 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 1152 * Yk_q3_n15_d3_M434677 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 434 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 91 * Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 15 * Yk_q3_n15_d3_M434677 9 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 198818780160 * S)
    (hC7 : 224 * Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 429 * Yk_q3_n15_d3_M434677 13 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 1845043200 * S)
    (hC8 : 128 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 429 * Yk_q3_n15_d3_M434677 14 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 527155200 * S)
    (hC9 : 240 * Yk_q3_n15_d3_M434677 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 96 * Yk_q3_n15_d3_M434677 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 28 * Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + Yk_q3_n15_d3_M434677 9 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 1985984000 * S)
    (hC10 : 896 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 198 * Yk_q3_n15_d3_M434677 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 429 * Yk_q3_n15_d3_M434677 13 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 3690086400 * S)
    (hC11 : 1152 * Yk_q3_n15_d3_M434677 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 1792 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 594 * Yk_q3_n15_d3_M434677 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 2145 * Yk_q3_n15_d3_M434677 13 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 16974397440 * S)
    (hC12 : 2 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 8236800 * S)
    (hC13 : 27456 * Yk_q3_n15_d3_M434677 2 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 23760 * Yk_q3_n15_d3_M434677 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 9504 * Yk_q3_n15_d3_M434677 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 4260 * Yk_q3_n15_d3_M434677 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 1908 * Yk_q3_n15_d3_M434677 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 567 * Yk_q3_n15_d3_M434677 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 154 * Yk_q3_n15_d3_M434677 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 + 21 * Yk_q3_n15_d3_M434677 9 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 >= 850388098560 * S)
    : False := by
  simp only [Yk_q3_n15_d3_M434677, k3_15_12_0, k3_15_12_10, k3_15_12_11, k3_15_12_12, k3_15_12_13, k3_15_12_14, k3_15_12_15, k3_15_12_3, k3_15_12_4, k3_15_12_5, k3_15_12_6, k3_15_12_7, k3_15_12_8, k3_15_12_9, k3_15_13_0, k3_15_13_10, k3_15_13_11, k3_15_13_12, k3_15_13_13, k3_15_13_14, k3_15_13_15, k3_15_13_3, k3_15_13_4, k3_15_13_5, k3_15_13_6, k3_15_13_7, k3_15_13_8, k3_15_13_9, k3_15_14_0, k3_15_14_10, k3_15_14_11, k3_15_14_12, k3_15_14_13, k3_15_14_14, k3_15_14_15, k3_15_14_3, k3_15_14_4, k3_15_14_5, k3_15_14_6, k3_15_14_7, k3_15_14_8, k3_15_14_9, k3_15_15_0, k3_15_15_10, k3_15_15_11, k3_15_15_12, k3_15_15_13, k3_15_15_14, k3_15_15_15, k3_15_15_3, k3_15_15_4, k3_15_15_5, k3_15_15_6, k3_15_15_7, k3_15_15_8, k3_15_15_9, k3_15_2_0, k3_15_2_10, k3_15_2_11, k3_15_2_12, k3_15_2_13, k3_15_2_14, k3_15_2_15, k3_15_2_3, k3_15_2_4, k3_15_2_5, k3_15_2_6, k3_15_2_7, k3_15_2_8, k3_15_2_9, k3_15_3_0, k3_15_3_10, k3_15_3_11, k3_15_3_12, k3_15_3_13, k3_15_3_14, k3_15_3_15, k3_15_3_3, k3_15_3_4, k3_15_3_5, k3_15_3_6, k3_15_3_7, k3_15_3_8, k3_15_3_9, k3_15_4_0, k3_15_4_10, k3_15_4_11, k3_15_4_12, k3_15_4_13, k3_15_4_14, k3_15_4_15, k3_15_4_3, k3_15_4_4, k3_15_4_5, k3_15_4_6, k3_15_4_7, k3_15_4_8, k3_15_4_9, k3_15_5_0, k3_15_5_10, k3_15_5_11, k3_15_5_12, k3_15_5_13, k3_15_5_14, k3_15_5_15, k3_15_5_3, k3_15_5_4, k3_15_5_5, k3_15_5_6, k3_15_5_7, k3_15_5_8, k3_15_5_9, k3_15_6_0, k3_15_6_10, k3_15_6_11, k3_15_6_12, k3_15_6_13, k3_15_6_14, k3_15_6_15, k3_15_6_3, k3_15_6_4, k3_15_6_5, k3_15_6_6, k3_15_6_7, k3_15_6_8, k3_15_6_9, k3_15_7_0, k3_15_7_10, k3_15_7_11, k3_15_7_12, k3_15_7_13, k3_15_7_14, k3_15_7_15, k3_15_7_3, k3_15_7_4, k3_15_7_5, k3_15_7_6, k3_15_7_7, k3_15_7_8, k3_15_7_9, k3_15_8_0, k3_15_8_10, k3_15_8_11, k3_15_8_12, k3_15_8_13, k3_15_8_14, k3_15_8_15, k3_15_8_3, k3_15_8_4, k3_15_8_5, k3_15_8_6, k3_15_8_7, k3_15_8_8, k3_15_8_9, k3_15_9_0, k3_15_9_10, k3_15_9_11, k3_15_9_12, k3_15_9_13, k3_15_9_14, k3_15_9_15, k3_15_9_3, k3_15_9_4, k3_15_9_5, k3_15_9_6, k3_15_9_7, k3_15_9_8, k3_15_9_9] at hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10 hC11 hC12 hC13
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 29797457211141704190523047040334927282251638772212035529438435) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 46963258443849165685185570734234010152283747234257643223271040) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3090106673852566739603981201492750084581301002303087849728000) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 30140565651593067168657409293434178630069776028859119523807440) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 7593523297413562467108414617441618021865778885458423803577120) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 659406692001915141089135271204836977229896909629653805935200) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 7965151316661659160631748392545054032387201322662793457957890) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 27810960064673100656435830813434750761231709020727790647552000) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 47027560942693750068348088910217790349721674628800118213048000) (Int.sub_nonpos_of_le hC9)
  have hm10 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1859143325357645034474130530306949975814209338859878256721520) (Int.sub_nonpos_of_le hC10)
  have hm11 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 816237078067433182412484269609015876698098289212416751778272) (Int.sub_nonpos_of_le hC11)
  have hm12 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 382919756875815710056552289390713413885499475523443221520113440) (Int.sub_nonpos_of_le hC12)
  have hm13 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 744936430324024263949514723189077747529444247579549224083200) (Int.sub_nonpos_of_le hC13)
  have heq : 17286962108637303410004914775108658611880798962967562626345761304683552 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 + X13 + X14 + X15 - 434676 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10 hC11 hC12 hC13 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) hm10) hm11) hm12) hm13) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 heq
  omega

def Yk_q3_n10_d4_M888 (k : Nat) (S X4 X5 X6 X7 X8 X9 X10 : Int) : Int :=
  888 * (krawtchouk3 10 k 0 * S + krawtchouk3 10 k 4 * X4 + krawtchouk3 10 k 5 * X5 + krawtchouk3 10 k 6 * X6 + krawtchouk3 10 k 7 * X7 + krawtchouk3 10 k 8 * X8 + krawtchouk3 10 k 9 * X9 + krawtchouk3 10 k 10 * X10)
theorem cap_check_q3_n10_d4_M888_6 : 3^3 * (26 * 33 * 33 + 30 * 30) - 888 * 888 = 234 := by decide
theorem rho_check_q3_n10_d4_M888_7 : (888 % 243) * (243 - (888 % 243)) = 13356 := by decide
/-- Record refutation: A_3(10, 4) <= 887 (Brouwer 891 -> 887, excluding M = 888, 7 active cuts). -/
theorem ternary_A3_10_4_M888_infeasible
    (S X4 X5 X6 X7 X8 X9 X10 : Int)
    (hS : S > 0)
    (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0) (_hX8 : X8 >= 0) (_hX9 : X9 >= 0) (_hX10 : X10 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 + X9 + X10 = 887 * S)
    (hC1 : Yk_q3_n10_d4_M888 1 S X4 X5 X6 X7 X8 X9 X10 >= 0)
    (hC2 : Yk_q3_n10_d4_M888 2 S X4 X5 X6 X7 X8 X9 X10 >= 0)
    (hC3 : Yk_q3_n10_d4_M888 5 S X4 X5 X6 X7 X8 X9 X10 >= 0)
    (hC4 : Yk_q3_n10_d4_M888 8 S X4 X5 X6 X7 X8 X9 X10 >= 0)
    (hC5 : Yk_q3_n10_d4_M888 9 S X4 X5 X6 X7 X8 X9 X10 >= 0)
    (hC6 : 36 * Yk_q3_n10_d4_M888 1 S X4 X5 X6 X7 X8 X9 X10 + 8 * Yk_q3_n10_d4_M888 2 S X4 X5 X6 X7 X8 X9 X10 + Yk_q3_n10_d4_M888 3 S X4 X5 X6 X7 X8 X9 X10 <= 28080 * S)
    (hC7 : 243 * 888 * (252 * S + 6 * X4 + X5) >= 252 * (888 * 888 + 13356) * S)
    : False := by
  simp only [Yk_q3_n10_d4_M888, k3_10_1_0, k3_10_1_10, k3_10_1_4, k3_10_1_5, k3_10_1_6, k3_10_1_7, k3_10_1_8, k3_10_1_9, k3_10_2_0, k3_10_2_10, k3_10_2_4, k3_10_2_5, k3_10_2_6, k3_10_2_7, k3_10_2_8, k3_10_2_9, k3_10_3_0, k3_10_3_10, k3_10_3_4, k3_10_3_5, k3_10_3_6, k3_10_3_7, k3_10_3_8, k3_10_3_9, k3_10_5_0, k3_10_5_10, k3_10_5_4, k3_10_5_5, k3_10_5_6, k3_10_5_7, k3_10_5_8, k3_10_5_9, k3_10_8_0, k3_10_8_10, k3_10_8_4, k3_10_8_5, k3_10_8_6, k3_10_8_7, k3_10_8_8, k3_10_8_9, k3_10_9_0, k3_10_9_10, k3_10_9_4, k3_10_9_5, k3_10_9_6, k3_10_9_7, k3_10_9_8, k3_10_9_9] at hC1 hC2 hC3 hC4 hC5 hC6
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 513) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 80) (Int.neg_nonpos_of_nonneg hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2) (Int.neg_nonpos_of_nonneg hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2) (Int.neg_nonpos_of_nonneg hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3) (Int.neg_nonpos_of_nonneg hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 21) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3) (Int.sub_nonpos_of_le hC7)
  have heq : 484848 * (X4 + X5 + X6 + X7 + X8 + X9 + X10 - 887 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 heq
  omega

def Yk_q3_n12_d5_M1547 (k : Nat) (S X5 X6 X7 X8 X9 X10 X11 X12 : Int) : Int :=
  1547 * (krawtchouk3 12 k 0 * S + krawtchouk3 12 k 5 * X5 + krawtchouk3 12 k 6 * X6 + krawtchouk3 12 k 7 * X7 + krawtchouk3 12 k 8 * X8 + krawtchouk3 12 k 9 * X9 + krawtchouk3 12 k 10 * X10 + krawtchouk3 12 k 11 * X11 + krawtchouk3 12 k 12 * X12)
theorem floor_check_q3_n12_d5_M1547_1 : 16 * choose 12 4 = 7920 := by decide
theorem floor_check_q3_n12_d5_M1547_2 : 32 * choose 12 5 = 25344 := by decide
theorem floor_check_q3_n12_d5_M1547_3 : 2048 * choose 12 11 = 24576 := by decide
theorem floor_check_q3_n12_d5_M1547_4 : 4096 * choose 12 12 = 4096 := by decide
theorem rho_check_q3_n12_d5_M1547_5 : (1547 % 243) * (243 - (1547 % 243)) = 13706 := by decide
theorem rho_check_q3_n12_d5_M1547_6 : (1547 % 81) * (81 - (1547 % 81)) = 584 := by decide
theorem rho_check_q3_n12_d5_M1547_7 : (1547 % 27) * (27 - (1547 % 27)) = 152 := by decide
theorem rho_check_q3_n12_d5_M1547_8 : (1547 % 27) * (27 - (1547 % 27)) = 152 := by decide
/-- Record refutation: A_3(12, 5) <= 1546 (Brouwer 1557 -> 1546, excluding M = 1547, 8 active cuts). -/
theorem ternary_A3_12_5_M1547_infeasible
    (S X5 X6 X7 X8 X9 X10 X11 X12 : Int)
    (hS : S > 0)
    (hX5 : X5 >= 0) (hX6 : X6 >= 0) (_hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0) (hX12 : X12 >= 0)
    (hsum : X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 = 1546 * S)
    (hC1 : Yk_q3_n12_d5_M1547 4 S X5 X6 X7 X8 X9 X10 X11 X12 >= 7920 * S)
    (hC2 : Yk_q3_n12_d5_M1547 5 S X5 X6 X7 X8 X9 X10 X11 X12 >= 25344 * S)
    (hC3 : Yk_q3_n12_d5_M1547 11 S X5 X6 X7 X8 X9 X10 X11 X12 >= 24576 * S)
    (hC4 : Yk_q3_n12_d5_M1547 12 S X5 X6 X7 X8 X9 X10 X11 X12 >= 4096 * S)
    (hC5 : 243 * 1547 * (792 * S + 21 * X5 + 6 * X6 + X7) >= 792 * (1547 * 1547 + 13706) * S)
    (hC6 : 960 * Yk_q3_n12_d5_M1547 2 S X5 X6 X7 X8 X9 X10 X11 X12 + 144 * Yk_q3_n12_d5_M1547 3 S X5 X6 X7 X8 X9 X10 X11 X12 + 48 * Yk_q3_n12_d5_M1547 4 S X5 X6 X7 X8 X9 X10 X11 X12 + 5 * Yk_q3_n12_d5_M1547 5 S X5 X6 X7 X8 X9 X10 X11 X12 >= 7400448 * S)
    (hC7 : 64 * Yk_q3_n12_d5_M1547 4 S X5 X6 X7 X8 X9 X10 X11 X12 + 8 * Yk_q3_n12_d5_M1547 8 S X5 X6 X7 X8 X9 X10 X11 X12 + 165 * Yk_q3_n12_d5_M1547 12 S X5 X6 X7 X8 X9 X10 X11 X12 >= 12840960 * S)
    (hC8 : 48 * Yk_q3_n12_d5_M1547 3 S X5 X6 X7 X8 X9 X10 X11 X12 + 8 * Yk_q3_n12_d5_M1547 4 S X5 X6 X7 X8 X9 X10 X11 X12 + 5 * Yk_q3_n12_d5_M1547 5 S X5 X6 X7 X8 X9 X10 X11 X12 >= 1605120 * S)
    : False := by
  simp only [Yk_q3_n12_d5_M1547, k3_12_11_0, k3_12_11_10, k3_12_11_11, k3_12_11_12, k3_12_11_5, k3_12_11_6, k3_12_11_7, k3_12_11_8, k3_12_11_9, k3_12_12_0, k3_12_12_10, k3_12_12_11, k3_12_12_12, k3_12_12_5, k3_12_12_6, k3_12_12_7, k3_12_12_8, k3_12_12_9, k3_12_2_0, k3_12_2_10, k3_12_2_11, k3_12_2_12, k3_12_2_5, k3_12_2_6, k3_12_2_7, k3_12_2_8, k3_12_2_9, k3_12_3_0, k3_12_3_10, k3_12_3_11, k3_12_3_12, k3_12_3_5, k3_12_3_6, k3_12_3_7, k3_12_3_8, k3_12_3_9, k3_12_4_0, k3_12_4_10, k3_12_4_11, k3_12_4_12, k3_12_4_5, k3_12_4_6, k3_12_4_7, k3_12_4_8, k3_12_4_9, k3_12_5_0, k3_12_5_10, k3_12_5_11, k3_12_5_12, k3_12_5_5, k3_12_5_6, k3_12_5_7, k3_12_5_8, k3_12_5_9, k3_12_8_0, k3_12_8_10, k3_12_8_11, k3_12_8_12, k3_12_8_5, k3_12_8_6, k3_12_8_7, k3_12_8_8, k3_12_8_9] at hC1 hC2 hC3 hC4 hC6 hC7 hC8
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2202518448) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 465132525) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2070743840) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 5047438110) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 338848992) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 18039450) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 25884298) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 235311800) (Int.sub_nonpos_of_le hC8)
  have heq : 112457494102317 * (X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 - 1546 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 heq
  omega

def Yk_q3_n16_d5_M77195 (k : Nat) (S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 : Int) : Int :=
  77195 * (krawtchouk3 16 k 0 * S + krawtchouk3 16 k 5 * X5 + krawtchouk3 16 k 6 * X6 + krawtchouk3 16 k 7 * X7 + krawtchouk3 16 k 8 * X8 + krawtchouk3 16 k 9 * X9 + krawtchouk3 16 k 10 * X10 + krawtchouk3 16 k 11 * X11 + krawtchouk3 16 k 12 * X12 + krawtchouk3 16 k 13 * X13 + krawtchouk3 16 k 14 * X14 + krawtchouk3 16 k 15 * X15 + krawtchouk3 16 k 16 * X16)
theorem floor_check_q3_n16_d5_M77195_1 : 32 * choose 16 5 = 139776 := by decide
theorem floor_check_q3_n16_d5_M77195_2 : 16384 * choose 16 14 = 1966080 := by decide
theorem floor_check_q3_n16_d5_M77195_3 : 32768 * choose 16 15 = 524288 := by decide
theorem rho_check_q3_n16_d5_M77195_4 : (77195 % 2187) * (2187 - (77195 % 2187)) = 999050 := by decide
theorem rho_check_q3_n16_d5_M77195_5 : (77195 % 9) * (9 - (77195 % 9)) = 14 := by decide
theorem rho_check_q3_n16_d5_M77195_6 : (77195 % 81) * (81 - (77195 % 81)) = 158 := by decide
theorem rho_check_q3_n16_d5_M77195_7 : (77195 % 27) * (27 - (77195 % 27)) = 50 := by decide
theorem rho_check_q3_n16_d5_M77195_8 : (77195 % 27) * (27 - (77195 % 27)) = 50 := by decide
theorem rho_check_q3_n16_d5_M77195_9 : (77195 % 27) * (27 - (77195 % 27)) = 50 := by decide
theorem rho_check_q3_n16_d5_M77195_10 : (77195 % 27) * (27 - (77195 % 27)) = 50 := by decide
theorem rho_check_q3_n16_d5_M77195_11 : (77195 % 27) * (27 - (77195 % 27)) = 50 := by decide
theorem rho_check_q3_n16_d5_M77195_12 : (77195 % 243) * (243 - (77195 % 243)) = 12956 := by decide
/-- Record refutation: A_3(16, 5) <= 77194 (Brouwer 77217 -> 77194, excluding M = 77195, 12 active cuts). -/
theorem ternary_A3_16_5_M77195_infeasible
    (S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 : Int)
    (hS : S > 0)
    (hX5 : X5 >= 0) (_hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0) (hX12 : X12 >= 0) (hX13 : X13 >= 0) (hX14 : X14 >= 0) (hX15 : X15 >= 0) (hX16 : X16 >= 0)
    (hsum : X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 + X13 + X14 + X15 + X16 = 77194 * S)
    (hC1 : Yk_q3_n16_d5_M77195 5 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 139776 * S)
    (hC2 : Yk_q3_n16_d5_M77195 14 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 1966080 * S)
    (hC3 : Yk_q3_n16_d5_M77195 15 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 524288 * S)
    (hC4 : 2187 * 77195 * (11440 * S + 330 * X5 + 120 * X6 + 36 * X7 + 8 * X8 + X9) >= 11440 * (77195 * 77195 + 999050) * S)
    (hC5 : Yk_q3_n16_d5_M77195 6 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 896896 * S)
    (hC6 : 1144 * Yk_q3_n16_d5_M77195 3 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 176 * Yk_q3_n16_d5_M77195 4 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 110 * Yk_q3_n16_d5_M77195 5 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 30 * Yk_q3_n16_d5_M77195 6 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 7 * Yk_q3_n16_d5_M77195 7 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 101221120 * S)
    (hC7 : 2816 * Yk_q3_n16_d5_M77195 5 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 96 * Yk_q3_n16_d5_M77195 10 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 1001 * Yk_q3_n16_d5_M77195 15 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 3280076800 * S)
    (hC8 : 16 * Yk_q3_n16_d5_M77195 6 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 7 * Yk_q3_n16_d5_M77195 7 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + Yk_q3_n16_d5_M77195 10 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 51251200 * S)
    (hC9 : 22528 * Yk_q3_n16_d5_M77195 4 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 896 * Yk_q3_n16_d5_M77195 7 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 440 * Yk_q3_n16_d5_M77195 11 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 5005 * Yk_q3_n16_d5_M77195 15 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 16400384000 * S)
    (hC10 : 1280 * Yk_q3_n16_d5_M77195 6 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 1344 * Yk_q3_n16_d5_M77195 7 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 80 * Yk_q3_n16_d5_M77195 10 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 220 * Yk_q3_n16_d5_M77195 11 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 1001 * Yk_q3_n16_d5_M77195 14 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 20020 * Yk_q3_n16_d5_M77195 16 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 16400384000 * S)
    (hC11 : 135168 * Yk_q3_n16_d5_M77195 4 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 28160 * Yk_q3_n16_d5_M77195 5 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 240 * Yk_q3_n16_d5_M77195 10 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 4004 * Yk_q3_n16_d5_M77195 14 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 15015 * Yk_q3_n16_d5_M77195 15 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 49201152000 * S)
    (hC12 : 32032 * Yk_q3_n16_d5_M77195 2 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 22880 * Yk_q3_n16_d5_M77195 3 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 5280 * Yk_q3_n16_d5_M77195 4 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 1210 * Yk_q3_n16_d5_M77195 5 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 290 * Yk_q3_n16_d5_M77195 6 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 + 21 * Yk_q3_n16_d5_M77195 7 S X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 >= 33200527360 * S)
    : False := by
  simp only [Yk_q3_n16_d5_M77195, k3_16_10_0, k3_16_10_10, k3_16_10_11, k3_16_10_12, k3_16_10_13, k3_16_10_14, k3_16_10_15, k3_16_10_16, k3_16_10_5, k3_16_10_6, k3_16_10_7, k3_16_10_8, k3_16_10_9, k3_16_11_0, k3_16_11_10, k3_16_11_11, k3_16_11_12, k3_16_11_13, k3_16_11_14, k3_16_11_15, k3_16_11_16, k3_16_11_5, k3_16_11_6, k3_16_11_7, k3_16_11_8, k3_16_11_9, k3_16_14_0, k3_16_14_10, k3_16_14_11, k3_16_14_12, k3_16_14_13, k3_16_14_14, k3_16_14_15, k3_16_14_16, k3_16_14_5, k3_16_14_6, k3_16_14_7, k3_16_14_8, k3_16_14_9, k3_16_15_0, k3_16_15_10, k3_16_15_11, k3_16_15_12, k3_16_15_13, k3_16_15_14, k3_16_15_15, k3_16_15_16, k3_16_15_5, k3_16_15_6, k3_16_15_7, k3_16_15_8, k3_16_15_9, k3_16_16_0, k3_16_16_10, k3_16_16_11, k3_16_16_12, k3_16_16_13, k3_16_16_14, k3_16_16_15, k3_16_16_16, k3_16_16_5, k3_16_16_6, k3_16_16_7, k3_16_16_8, k3_16_16_9, k3_16_2_0, k3_16_2_10, k3_16_2_11, k3_16_2_12, k3_16_2_13, k3_16_2_14, k3_16_2_15, k3_16_2_16, k3_16_2_5, k3_16_2_6, k3_16_2_7, k3_16_2_8, k3_16_2_9, k3_16_3_0, k3_16_3_10, k3_16_3_11, k3_16_3_12, k3_16_3_13, k3_16_3_14, k3_16_3_15, k3_16_3_16, k3_16_3_5, k3_16_3_6, k3_16_3_7, k3_16_3_8, k3_16_3_9, k3_16_4_0, k3_16_4_10, k3_16_4_11, k3_16_4_12, k3_16_4_13, k3_16_4_14, k3_16_4_15, k3_16_4_16, k3_16_4_5, k3_16_4_6, k3_16_4_7, k3_16_4_8, k3_16_4_9, k3_16_5_0, k3_16_5_10, k3_16_5_11, k3_16_5_12, k3_16_5_13, k3_16_5_14, k3_16_5_15, k3_16_5_16, k3_16_5_5, k3_16_5_6, k3_16_5_7, k3_16_5_8, k3_16_5_9, k3_16_6_0, k3_16_6_10, k3_16_6_11, k3_16_6_12, k3_16_6_13, k3_16_6_14, k3_16_6_15, k3_16_6_16, k3_16_6_5, k3_16_6_6, k3_16_6_7, k3_16_6_8, k3_16_6_9, k3_16_7_0, k3_16_7_10, k3_16_7_11, k3_16_7_12, k3_16_7_13, k3_16_7_14, k3_16_7_15, k3_16_7_16, k3_16_7_5, k3_16_7_6, k3_16_7_7, k3_16_7_8, k3_16_7_9] at hC1 hC2 hC3 hC5 hC6 hC7 hC8 hC9 hC10 hC11 hC12
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 11804727643607074737622455592004129073368) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 975363919109105180915907921372043710548) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 4900316805405250968050896971864935234616) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 136311671340242506416243742327379600896) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 15408681839347098414771177651482055914068) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 36788661299213176447565782730400744560) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 8024856296696256728508285484306151471) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1721875312688737017940578928546952142) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 968122665768767801251731124484230120) (Int.sub_nonpos_of_le hC9)
  have hm10 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3097992530460056964005539598349536384) (Int.sub_nonpos_of_le hC10)
  have hm11 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 364936864054170932731657908179804992) (Int.sub_nonpos_of_le hC11)
  have hm12 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 4792207195555400616196069066196939094) (Int.sub_nonpos_of_le hC12)
  have heq : 40354095334033457970582275596356847839450752680 * (X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 + X13 + X14 + X15 + X16 - 77194 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10 hC11 hC12 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) hm10) hm11) hm12) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 heq
  omega

/-! ## Part IV: All 13 Quaternary Code Record-Breaking Farkas Refutations -/

def Yk_q4_n6_d3_M172 (k : Nat) (S X3 X4 X5 X6 : Int) : Int :=
  172 * (krawtchouk4 6 k 0 * S + krawtchouk4 6 k 3 * X3 + krawtchouk4 6 k 4 * X4 + krawtchouk4 6 k 5 * X5 + krawtchouk4 6 k 6 * X6)
theorem rho_check_q4_n6_d3_M172_2 : (172 % 64) * (64 - (172 % 64)) = 880 := by decide
theorem rho_check_q4_n6_d3_M172_3 : (172 % 16) * (16 - (172 % 16)) = 48 := by decide
theorem rho_check_q4_n6_d3_M172_4 : (172 % 8) * (8 - (172 % 8)) = 16 := by decide
/-- Record refutation: A_4(6, 3) <= 171 (Brouwer 176 -> 171, excluding M = 172, 4 active cuts). -/
theorem quaternary_A4_6_3_M172_infeasible
    (S X3 X4 X5 X6 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0)
    (hsum : X3 + X4 + X5 + X6 = 171 * S)
    (hC1 : Yk_q4_n6_d3_M172 6 S X3 X4 X5 X6 >= 0)
    (hC2 : 10 * Yk_q4_n6_d3_M172 1 S X3 X4 X5 X6 + 4 * Yk_q4_n6_d3_M172 2 S X3 X4 X5 X6 + Yk_q4_n6_d3_M172 3 S X3 X4 X5 X6 >= 17600 * S)
    (hC3 : 9 * Yk_q4_n6_d3_M172 3 S X3 X4 X5 X6 + 10 * Yk_q4_n6_d3_M172 6 S X3 X4 X5 X6 >= 38880 * S)
    (hC4 : 81 * Yk_q4_n6_d3_M172 2 S X3 X4 X5 X6 + 20 * Yk_q4_n6_d3_M172 6 S X3 X4 X5 X6 >= 58320 * S)
    : False := by
  simp only [Yk_q4_n6_d3_M172, k4_6_1_0, k4_6_1_3, k4_6_1_4, k4_6_1_5, k4_6_1_6, k4_6_2_0, k4_6_2_3, k4_6_2_4, k4_6_2_5, k4_6_2_6, k4_6_3_0, k4_6_3_3, k4_6_3_4, k4_6_3_5, k4_6_3_6, k4_6_6_0, k4_6_6_3, k4_6_6_4, k4_6_6_5, k4_6_6_6] at hC1 hC2 hC3 hC4
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 55) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 81) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 6) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1) (Int.sub_nonpos_of_le hC4)
  have heq : -232200 * (X3 + X4 + X5 + X6 - 171 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) heq
  clear hm1 hm2 hm3 hm4 heq
  omega

def Yk_q4_n7_d3_M585 (k : Nat) (S X3 X4 X5 X6 X7 : Int) : Int :=
  585 * (krawtchouk4 7 k 0 * S + krawtchouk4 7 k 3 * X3 + krawtchouk4 7 k 4 * X4 + krawtchouk4 7 k 5 * X5 + krawtchouk4 7 k 6 * X6 + krawtchouk4 7 k 7 * X7)
theorem rho_check_q4_n7_d3_M585_1 : (585 % 256) * (256 - (585 % 256)) = 13359 := by decide
theorem rho_check_q4_n7_d3_M585_2 : (585 % 64) * (64 - (585 % 64)) = 495 := by decide
theorem rho_check_q4_n7_d3_M585_3 : (585 % 16) * (16 - (585 % 16)) = 63 := by decide
theorem rho_check_q4_n7_d3_M585_4 : (585 % 32) * (32 - (585 % 32)) = 207 := by decide
theorem rho_check_q4_n7_d3_M585_5 : (585 % 32) * (32 - (585 % 32)) = 207 := by decide
/-- Record refutation: A_4(7, 3) <= 584 (Brouwer 596 -> 584, excluding M = 585, 5 active cuts). -/
theorem quaternary_A4_7_3_M585_infeasible
    (S X3 X4 X5 X6 X7 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (_hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 = 584 * S)
    (hC1 : 20 * Yk_q4_n7_d3_M585 1 S X3 X4 X5 X6 X7 + 10 * Yk_q4_n7_d3_M585 2 S X3 X4 X5 X6 X7 + 4 * Yk_q4_n7_d3_M585 3 S X3 X4 X5 X6 X7 + Yk_q4_n7_d3_M585 4 S X3 X4 X5 X6 X7 >= 467565 * S)
    (hC2 : 90 * Yk_q4_n7_d3_M585 2 S X3 X4 X5 X6 X7 + 24 * Yk_q4_n7_d3_M585 3 S X3 X4 X5 X6 X7 + 7 * Yk_q4_n7_d3_M585 4 S X3 X4 X5 X6 X7 >= 467775 * S)
    (hC3 : Yk_q4_n7_d3_M585 4 S X3 X4 X5 X6 X7 >= 11907 * S)
    (hC4 : 810 * Yk_q4_n7_d3_M585 2 S X3 X4 X5 X6 X7 + 27 * Yk_q4_n7_d3_M585 4 S X3 X4 X5 X6 X7 + 112 * Yk_q4_n7_d3_M585 7 S X3 X4 X5 X6 X7 >= 3168963 * S)
    (hC5 : 81 * Yk_q4_n7_d3_M585 3 S X3 X4 X5 X6 X7 + 27 * Yk_q4_n7_d3_M585 4 S X3 X4 X5 X6 X7 + 85 * Yk_q4_n7_d3_M585 7 S X3 X4 X5 X6 X7 >= 2263545 * S)
    : False := by
  simp only [Yk_q4_n7_d3_M585, k4_7_1_0, k4_7_1_3, k4_7_1_4, k4_7_1_5, k4_7_1_6, k4_7_1_7, k4_7_2_0, k4_7_2_3, k4_7_2_4, k4_7_2_5, k4_7_2_6, k4_7_2_7, k4_7_3_0, k4_7_3_3, k4_7_3_4, k4_7_3_5, k4_7_3_6, k4_7_3_7, k4_7_4_0, k4_7_4_3, k4_7_4_4, k4_7_4_5, k4_7_4_6, k4_7_4_7, k4_7_7_0, k4_7_7_3, k4_7_7_4, k4_7_7_5, k4_7_7_6, k4_7_7_7] at hC1 hC2 hC3 hC4 hC5
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 4384041270) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 43725346) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1343981310) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 5964682) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 95305245) (Int.sub_nonpos_of_le hC5)
  have heq : -76926308419935 * (X3 + X4 + X5 + X6 + X7 - 584 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) heq
  clear hm1 hm2 hm3 hm4 hm5 heq
  omega

def Yk_q4_n8_d3_M2250 (k : Nat) (S X3 X4 X5 X6 X7 X8 : Int) : Int :=
  2250 * (krawtchouk4 8 k 0 * S + krawtchouk4 8 k 3 * X3 + krawtchouk4 8 k 4 * X4 + krawtchouk4 8 k 5 * X5 + krawtchouk4 8 k 6 * X6 + krawtchouk4 8 k 7 * X7 + krawtchouk4 8 k 8 * X8)
theorem cap_check_q4_n8_d3_M2250_2 : 4^1 * (3 * 584 * 584 + 498 * 498) - 2250 * 2250 = 22188 := by decide
theorem rho_check_q4_n8_d3_M2250_3 : (2250 % 1024) * (1024 - (2250 % 1024)) = 166044 := by decide
theorem rho_check_q4_n8_d3_M2250_4 : (2250 % 16) * (16 - (2250 % 16)) = 60 := by decide
theorem rho_check_q4_n8_d3_M2250_5 : (2250 % 16) * (16 - (2250 % 16)) = 60 := by decide
theorem rho_check_q4_n8_d3_M2250_6 : (2250 % 32) * (32 - (2250 % 32)) = 220 := by decide
/-- Record refutation: A_4(8, 3) <= 2249 (Brouwer 2340 -> 2249, excluding M = 2250, 6 active cuts). -/
theorem quaternary_A4_8_3_M2250_infeasible
    (S X3 X4 X5 X6 X7 X8 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0) (_hX8 : X8 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 = 2249 * S)
    (hC1 : Yk_q4_n8_d3_M2250 8 S X3 X4 X5 X6 X7 X8 >= 0)
    (hC2 : Yk_q4_n8_d3_M2250 1 S X3 X4 X5 X6 X7 X8 <= 177504 * S)
    (hC3 : 35 * Yk_q4_n8_d3_M2250 1 S X3 X4 X5 X6 X7 X8 + 20 * Yk_q4_n8_d3_M2250 2 S X3 X4 X5 X6 X7 X8 + 10 * Yk_q4_n8_d3_M2250 3 S X3 X4 X5 X6 X7 X8 + 4 * Yk_q4_n8_d3_M2250 4 S X3 X4 X5 X6 X7 X8 + Yk_q4_n8_d3_M2250 5 S X3 X4 X5 X6 X7 X8 >= 9298464 * S)
    (hC4 : 27 * Yk_q4_n8_d3_M2250 4 S X3 X4 X5 X6 X7 X8 + 35 * Yk_q4_n8_d3_M2250 8 S X3 X4 X5 X6 X7 X8 >= 1530900 * S)
    (hC5 : 81 * Yk_q4_n8_d3_M2250 4 S X3 X4 X5 X6 X7 X8 + 405 * Yk_q4_n8_d3_M2250 5 S X3 X4 X5 X6 X7 X8 + 140 * Yk_q4_n8_d3_M2250 8 S X3 X4 X5 X6 X7 X8 >= 27556200 * S)
    (hC6 : 45 * Yk_q4_n8_d3_M2250 3 S X3 X4 X5 X6 X7 X8 + 14 * Yk_q4_n8_d3_M2250 4 S X3 X4 X5 X6 X7 X8 + 15 * Yk_q4_n8_d3_M2250 5 S X3 X4 X5 X6 X7 X8 >= 2494800 * S)
    : False := by
  simp only [Yk_q4_n8_d3_M2250, k4_8_1_0, k4_8_1_3, k4_8_1_4, k4_8_1_5, k4_8_1_6, k4_8_1_7, k4_8_1_8, k4_8_2_0, k4_8_2_3, k4_8_2_4, k4_8_2_5, k4_8_2_6, k4_8_2_7, k4_8_2_8, k4_8_3_0, k4_8_3_3, k4_8_3_4, k4_8_3_5, k4_8_3_6, k4_8_3_7, k4_8_3_8, k4_8_4_0, k4_8_4_3, k4_8_4_4, k4_8_4_5, k4_8_4_6, k4_8_4_7, k4_8_4_8, k4_8_5_0, k4_8_5_3, k4_8_5_4, k4_8_5_5, k4_8_5_6, k4_8_5_7, k4_8_5_8, k4_8_8_0, k4_8_8_3, k4_8_8_4, k4_8_8_5, k4_8_8_6, k4_8_8_7, k4_8_8_8] at hC1 hC2 hC3 hC4 hC5 hC6
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 225) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 6075) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1215) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 59) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 54) (Int.sub_nonpos_of_le hC6)
  have heq : -114817500 * (X3 + X4 + X5 + X6 + X7 + X8 - 2249 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 heq
  omega

def Yk_q4_n9_d3_M8984 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 : Int) : Int :=
  8984 * (krawtchouk4 9 k 0 * S + krawtchouk4 9 k 3 * X3 + krawtchouk4 9 k 4 * X4 + krawtchouk4 9 k 5 * X5 + krawtchouk4 9 k 6 * X6 + krawtchouk4 9 k 7 * X7 + krawtchouk4 9 k 8 * X8 + krawtchouk4 9 k 9 * X9)
theorem cap_check_q4_n9_d3_M8984_3 : 4^1 * (3 * 2249 * 2249 + 2237 * 2237) - 8984 * 8984 = 432 := by decide
theorem rho_check_q4_n9_d3_M8984_4 : (8984 % 4096) * (4096 - (8984 % 4096)) = 2616768 := by decide
theorem rho_check_q4_n9_d3_M8984_5 : (8984 % 64) * (64 - (8984 % 64)) = 960 := by decide
theorem rho_check_q4_n9_d3_M8984_6 : (8984 % 64) * (64 - (8984 % 64)) = 960 := by decide
theorem rho_check_q4_n9_d3_M8984_7 : (8984 % 64) * (64 - (8984 % 64)) = 960 := by decide
/-- Record refutation: A_4(9, 3) <= 8983 (Brouwer 9344 -> 8983, excluding M = 8984, 7 active cuts). -/
theorem quaternary_A4_9_3_M8984_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0) (_hX8 : X8 >= 0) (_hX9 : X9 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 = 8983 * S)
    (hC1 : Yk_q4_n9_d3_M8984 5 S X3 X4 X5 X6 X7 X8 X9 >= 0)
    (hC2 : Yk_q4_n9_d3_M8984 9 S X3 X4 X5 X6 X7 X8 X9 >= 0)
    (hC3 : Yk_q4_n9_d3_M8984 1 S X3 X4 X5 X6 X7 X8 X9 <= 3888 * S)
    (hC4 : 4096 * 8984 * (84 * S + X3) >= 84 * (8984 * 8984 + 2616768) * S)
    (hC5 : 15 * Yk_q4_n9_d3_M8984 4 S X3 X4 X5 X6 X7 X8 X9 + Yk_q4_n9_d3_M8984 6 S X3 X4 X5 X6 X7 X8 X9 >= 3265920 * S)
    (hC6 : 3 * Yk_q4_n9_d3_M8984 4 S X3 X4 X5 X6 X7 X8 X9 + Yk_q4_n9_d3_M8984 6 S X3 X4 X5 X6 X7 X8 X9 >= 1399680 * S)
    (hC7 : 81 * Yk_q4_n9_d3_M8984 3 S X3 X4 X5 X6 X7 X8 X9 + 9 * Yk_q4_n9_d3_M8984 6 S X3 X4 X5 X6 X7 X8 X9 + 28 * Yk_q4_n9_d3_M8984 9 S X3 X4 X5 X6 X7 X8 X9 >= 19595520 * S)
    : False := by
  simp only [Yk_q4_n9_d3_M8984, k4_9_1_0, k4_9_1_3, k4_9_1_4, k4_9_1_5, k4_9_1_6, k4_9_1_7, k4_9_1_8, k4_9_1_9, k4_9_3_0, k4_9_3_3, k4_9_3_4, k4_9_3_5, k4_9_3_6, k4_9_3_7, k4_9_3_8, k4_9_3_9, k4_9_4_0, k4_9_4_3, k4_9_4_4, k4_9_4_5, k4_9_4_6, k4_9_4_7, k4_9_4_8, k4_9_4_9, k4_9_5_0, k4_9_5_3, k4_9_5_4, k4_9_5_5, k4_9_5_6, k4_9_5_7, k4_9_5_8, k4_9_5_9, k4_9_6_0, k4_9_6_3, k4_9_6_4, k4_9_6_5, k4_9_6_6, k4_9_6_7, k4_9_6_8, k4_9_6_9, k4_9_9_0, k4_9_9_3, k4_9_9_4, k4_9_9_5, k4_9_9_6, k4_9_9_7, k4_9_9_8, k4_9_9_9] at hC1 hC2 hC3 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1458) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 574) (Int.neg_nonpos_of_nonneg hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3402) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 486) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 45) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 423) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 20) (Int.sub_nonpos_of_le hC7)
  have heq : 81502848 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 - 8983 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 heq
  omega

def Yk_q4_n10_d3_M30247 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 : Int) : Int :=
  30247 * (krawtchouk4 10 k 0 * S + krawtchouk4 10 k 3 * X3 + krawtchouk4 10 k 4 * X4 + krawtchouk4 10 k 5 * X5 + krawtchouk4 10 k 6 * X6 + krawtchouk4 10 k 7 * X7 + krawtchouk4 10 k 8 * X8 + krawtchouk4 10 k 9 * X9 + krawtchouk4 10 k 10 * X10)
theorem floor_check_q4_n10_d3_M30247_1 : 729 * choose 10 6 = 153090 := by decide
theorem rho_check_q4_n10_d3_M30247_2 : (30247 % 4096) * (4096 - (30247 % 4096)) = 3970575 := by decide
theorem rho_check_q4_n10_d3_M30247_3 : (30247 % 1024) * (1024 - (30247 % 1024)) = 260623 := by decide
theorem rho_check_q4_n10_d3_M30247_4 : (30247 % 16) * (16 - (30247 % 16)) = 63 := by decide
theorem rho_check_q4_n10_d3_M30247_5 : (30247 % 16) * (16 - (30247 % 16)) = 63 := by decide
theorem rho_check_q4_n10_d3_M30247_6 : (30247 % 64) * (64 - (30247 % 64)) = 975 := by decide
theorem rho_check_q4_n10_d3_M30247_7 : (30247 % 32) * (32 - (30247 % 32)) = 175 := by decide
theorem rho_check_q4_n10_d3_M30247_8 : (30247 % 64) * (64 - (30247 % 64)) = 975 := by decide
/-- Record refutation: A_4(10, 3) <= 30246 (Brouwer 30427 -> 30246, excluding M = 30247, 8 active cuts). -/
theorem quaternary_A4_10_3_M30247_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (_hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 = 30246 * S)
    (hC1 : Yk_q4_n10_d3_M30247 6 S X3 X4 X5 X6 X7 X8 X9 X10 >= 153090 * S)
    (hC2 : 4096 * 30247 * (210 * S + 7 * X3 + X4) >= 210 * (30247 * 30247 + 3970575) * S)
    (hC3 : 5670 * Yk_q4_n10_d3_M30247 2 S X3 X4 X5 X6 X7 X8 X9 X10 + 1890 * Yk_q4_n10_d3_M30247 3 S X3 X4 X5 X6 X7 X8 X9 X10 + 945 * Yk_q4_n10_d3_M30247 4 S X3 X4 X5 X6 X7 X8 X9 X10 + 300 * Yk_q4_n10_d3_M30247 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 61 * Yk_q4_n10_d3_M30247 6 S X3 X4 X5 X6 X7 X8 X9 X10 >= 13299591690 * S)
    (hC4 : 135 * Yk_q4_n10_d3_M30247 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 216 * Yk_q4_n10_d3_M30247 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 378 * Yk_q4_n10_d3_M30247 9 S X3 X4 X5 X6 X7 X8 X9 X10 + 140 * Yk_q4_n10_d3_M30247 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 520812180 * S)
    (hC5 : 405 * Yk_q4_n10_d3_M30247 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 27 * Yk_q4_n10_d3_M30247 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 84 * Yk_q4_n10_d3_M30247 9 S X3 X4 X5 X6 X7 X8 X9 X10 + 280 * Yk_q4_n10_d3_M30247 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 260406090 * S)
    (hC6 : 3645 * Yk_q4_n10_d3_M30247 4 S X3 X4 X5 X6 X7 X8 X9 X10 + 405 * Yk_q4_n10_d3_M30247 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 336 * Yk_q4_n10_d3_M30247 9 S X3 X4 X5 X6 X7 X8 X9 X10 + 1190 * Yk_q4_n10_d3_M30247 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 4030094250 * S)
    (hC7 : 243 * Yk_q4_n10_d3_M30247 4 S X3 X4 X5 X6 X7 X8 X9 X10 + 540 * Yk_q4_n10_d3_M30247 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 135 * Yk_q4_n10_d3_M30247 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 84 * Yk_q4_n10_d3_M30247 9 S X3 X4 X5 X6 X7 X8 X9 X10 + 910 * Yk_q4_n10_d3_M30247 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 723350250 * S)
    (hC8 : 3402 * Yk_q4_n10_d3_M30247 3 S X3 X4 X5 X6 X7 X8 X9 X10 + 1134 * Yk_q4_n10_d3_M30247 4 S X3 X4 X5 X6 X7 X8 X9 X10 + 495 * Yk_q4_n10_d3_M30247 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 144 * Yk_q4_n10_d3_M30247 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 126 * Yk_q4_n10_d3_M30247 9 S X3 X4 X5 X6 X7 X8 X9 X10 + 1120 * Yk_q4_n10_d3_M30247 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 2686729500 * S)
    : False := by
  simp only [Yk_q4_n10_d3_M30247, k4_10_10_0, k4_10_10_10, k4_10_10_3, k4_10_10_4, k4_10_10_5, k4_10_10_6, k4_10_10_7, k4_10_10_8, k4_10_10_9, k4_10_2_0, k4_10_2_10, k4_10_2_3, k4_10_2_4, k4_10_2_5, k4_10_2_6, k4_10_2_7, k4_10_2_8, k4_10_2_9, k4_10_3_0, k4_10_3_10, k4_10_3_3, k4_10_3_4, k4_10_3_5, k4_10_3_6, k4_10_3_7, k4_10_3_8, k4_10_3_9, k4_10_4_0, k4_10_4_10, k4_10_4_3, k4_10_4_4, k4_10_4_5, k4_10_4_6, k4_10_4_7, k4_10_4_8, k4_10_4_9, k4_10_5_0, k4_10_5_10, k4_10_5_3, k4_10_5_4, k4_10_5_5, k4_10_5_6, k4_10_5_7, k4_10_5_8, k4_10_5_9, k4_10_6_0, k4_10_6_10, k4_10_6_3, k4_10_6_4, k4_10_6_5, k4_10_6_6, k4_10_6_7, k4_10_6_8, k4_10_6_9, k4_10_9_0, k4_10_9_10, k4_10_9_3, k4_10_9_4, k4_10_9_5, k4_10_9_6, k4_10_9_7, k4_10_9_8, k4_10_9_9] at hC1 hC3 hC4 hC5 hC6 hC7 hC8
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 10969035684564661673715900) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 27086497091367733896445800) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 95543199616817403514800) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 192838494686751306694224) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 441662611630264704036000) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 80154828749157910486200) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 85741510012475194941525) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 145968777192359922036500) (Int.sub_nonpos_of_le hC8)
  have heq : 34410072158939962479008379310470 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 - 30246 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 heq
  omega

def Yk_q4_n11_d3_M108468 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 X11 : Int) : Int :=
  108468 * (krawtchouk4 11 k 0 * S + krawtchouk4 11 k 3 * X3 + krawtchouk4 11 k 4 * X4 + krawtchouk4 11 k 5 * X5 + krawtchouk4 11 k 6 * X6 + krawtchouk4 11 k 7 * X7 + krawtchouk4 11 k 8 * X8 + krawtchouk4 11 k 9 * X9 + krawtchouk4 11 k 10 * X10 + krawtchouk4 11 k 11 * X11)
theorem rho_check_q4_n11_d3_M108468_2 : (108468 % 16384) * (16384 - (108468 % 16384)) = 63220080 := by decide
theorem rho_check_q4_n11_d3_M108468_3 : (108468 % 32) * (32 - (108468 % 32)) = 240 := by decide
theorem rho_check_q4_n11_d3_M108468_4 : (108468 % 8) * (8 - (108468 % 8)) = 16 := by decide
theorem rho_check_q4_n11_d3_M108468_5 : (108468 % 32) * (32 - (108468 % 32)) = 240 := by decide
theorem rho_check_q4_n11_d3_M108468_6 : (108468 % 256) * (256 - (108468 % 256)) = 13680 := by decide
theorem rho_check_q4_n11_d3_M108468_7 : (108468 % 4096) * (4096 - (108468 % 4096)) = 4188528 := by decide
theorem rho_check_q4_n11_d3_M108468_8 : (108468 % 128) * (128 - (108468 % 128)) = 3952 := by decide
theorem rho_check_q4_n11_d3_M108468_9 : (108468 % 32) * (32 - (108468 % 32)) = 240 := by decide
/-- Record refutation: A_4(11, 3) <= 108467 (Brouwer 109226 -> 108467, excluding M = 108468, 9 active cuts). -/
theorem quaternary_A4_11_3_M108468_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 X11 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 = 108467 * S)
    (hC1 : Yk_q4_n11_d3_M108468 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 0)
    (hC2 : 16384 * 108468 * (330 * S + 8 * X3 + X4) >= 330 * (108468 * 108468 + 63220080) * S)
    (hC3 : 1215 * Yk_q4_n11_d3_M108468 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 810 * Yk_q4_n11_d3_M108468 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 378 * Yk_q4_n11_d3_M108468 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 910 * Yk_q4_n11_d3_M108468 10 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 770 * Yk_q4_n11_d3_M108468 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 10912255200 * S)
    (hC4 : 243 * Yk_q4_n11_d3_M108468 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 616 * Yk_q4_n11_d3_M108468 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 436490208 * S)
    (hC5 : 243 * Yk_q4_n11_d3_M108468 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 189 * Yk_q4_n11_d3_M108468 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 63 * Yk_q4_n11_d3_M108468 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 56 * Yk_q4_n11_d3_M108468 10 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 616 * Yk_q4_n11_d3_M108468 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 2182451040 * S)
    (hC6 : 14742 * Yk_q4_n11_d3_M108468 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 10017 * Yk_q4_n11_d3_M108468 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 3510 * Yk_q4_n11_d3_M108468 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 1110 * Yk_q4_n11_d3_M108468 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 259 * Yk_q4_n11_d3_M108468 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 69110949600 * S)
    (hC7 : 4096 * 108468 * (240570 * S + 5832 * X3 + 729 * X4 + X7 + 8 * X8 + 36 * X9 + 120 * X10 + 330 * X11) >= 240570 * (108468 * 108468 + 4188528) * S)
    (hC8 : 945 * Yk_q4_n11_d3_M108468 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 270 * Yk_q4_n11_d3_M108468 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 60 * Yk_q4_n11_d3_M108468 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 22 * Yk_q4_n11_d3_M108468 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 2852197920 * S)
    (hC9 : 405 * Yk_q4_n11_d3_M108468 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 540 * Yk_q4_n11_d3_M108468 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 273 * Yk_q4_n11_d3_M108468 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 70 * Yk_q4_n11_d3_M108468 10 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 3637418400 * S)
    : False := by
  simp only [Yk_q4_n11_d3_M108468, k4_11_10_0, k4_11_10_10, k4_11_10_11, k4_11_10_3, k4_11_10_4, k4_11_10_5, k4_11_10_6, k4_11_10_7, k4_11_10_8, k4_11_10_9, k4_11_11_0, k4_11_11_10, k4_11_11_11, k4_11_11_3, k4_11_11_4, k4_11_11_5, k4_11_11_6, k4_11_11_7, k4_11_11_8, k4_11_11_9, k4_11_3_0, k4_11_3_10, k4_11_3_11, k4_11_3_3, k4_11_3_4, k4_11_3_5, k4_11_3_6, k4_11_3_7, k4_11_3_8, k4_11_3_9, k4_11_4_0, k4_11_4_10, k4_11_4_11, k4_11_4_3, k4_11_4_4, k4_11_4_5, k4_11_4_6, k4_11_4_7, k4_11_4_8, k4_11_4_9, k4_11_5_0, k4_11_5_10, k4_11_5_11, k4_11_5_3, k4_11_5_4, k4_11_5_5, k4_11_5_6, k4_11_5_7, k4_11_5_8, k4_11_5_9, k4_11_6_0, k4_11_6_10, k4_11_6_11, k4_11_6_3, k4_11_6_4, k4_11_6_5, k4_11_6_6, k4_11_6_7, k4_11_6_8, k4_11_6_9, k4_11_7_0, k4_11_7_10, k4_11_7_11, k4_11_7_3, k4_11_7_4, k4_11_7_5, k4_11_7_6, k4_11_7_7, k4_11_7_8, k4_11_7_9] at hC1 hC3 hC4 hC5 hC6 hC8 hC9
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 29232285962273012619490350453753888) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 102403755010921493354942419201928520) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 624694986057400739469463354695837) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 46957404972513464312809075506720) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2912570758127834397373114662769260) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 214180512334604941331618816446850) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 105353657418643511682039525927910) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1326761443975444663600190073773460) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 520739468734699433585681644464135) (Int.sub_nonpos_of_le hC9)
  have heq : 3415565820311693239689141366643877251879776 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 - 108467 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 heq
  omega

def Yk_q4_n12_d3_M416455 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : Int) : Int :=
  416455 * (krawtchouk4 12 k 0 * S + krawtchouk4 12 k 3 * X3 + krawtchouk4 12 k 4 * X4 + krawtchouk4 12 k 5 * X5 + krawtchouk4 12 k 6 * X6 + krawtchouk4 12 k 7 * X7 + krawtchouk4 12 k 8 * X8 + krawtchouk4 12 k 9 * X9 + krawtchouk4 12 k 10 * X10 + krawtchouk4 12 k 11 * X11 + krawtchouk4 12 k 12 * X12)
theorem rho_check_q4_n12_d3_M416455_1 : (416455 % 65536) * (65536 - (416455 % 65536)) = 982939983 := by decide
theorem rho_check_q4_n12_d3_M416455_2 : (416455 % 64) * (64 - (416455 % 64)) = 399 := by decide
theorem rho_check_q4_n12_d3_M416455_3 : (416455 % 16384) * (16384 - (416455 % 16384)) = 65321295 := by decide
theorem rho_check_q4_n12_d3_M416455_4 : (416455 % 32) * (32 - (416455 % 32)) = 175 := by decide
theorem rho_check_q4_n12_d3_M416455_5 : (416455 % 64) * (64 - (416455 % 64)) = 399 := by decide
theorem rho_check_q4_n12_d3_M416455_6 : (416455 % 128) * (128 - (416455 % 128)) = 4047 := by decide
theorem rho_check_q4_n12_d3_M416455_7 : (416455 % 32) * (32 - (416455 % 32)) = 175 := by decide
theorem rho_check_q4_n12_d3_M416455_8 : (416455 % 32) * (32 - (416455 % 32)) = 175 := by decide
theorem rho_check_q4_n12_d3_M416455_9 : (416455 % 32) * (32 - (416455 % 32)) = 175 := by decide
theorem rho_check_q4_n12_d3_M416455_10 : (416455 % 1024) * (1024 - (416455 % 1024)) = 222543 := by decide
/-- Record refutation: A_4(12, 3) <= 416454 (Brouwer 419430 -> 416454, excluding M = 416455, 10 active cuts). -/
theorem quaternary_A4_12_3_M416455_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (_hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0) (hX12 : X12 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 = 416454 * S)
    (hC1 : 65536 * 416455 * (495 * S + 9 * X3 + X4) >= 495 * (416455 * 416455 + 982939983) * S)
    (hC2 : 9 * Yk_q4_n12_d3_M416455 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 22 * Yk_q4_n12_d3_M416455 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 259166061 * S)
    (hC3 : 16384 * 416455 * (1082565 * S + 19683 * X3 + 2187 * X4 + X8 + 9 * X9 + 45 * X10 + 165 * X11 + 495 * X12) >= 1082565 * (416455 * 416455 + 65321295) * S)
    (hC4 : 8505 * Yk_q4_n12_d3_M416455 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 4860 * Yk_q4_n12_d3_M416455 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 2835 * Yk_q4_n12_d3_M416455 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 756 * Yk_q4_n12_d3_M416455 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 4620 * Yk_q4_n12_d3_M416455 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 6160 * Yk_q4_n12_d3_M416455 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 143223349500 * S)
    (hC5 : 12285 * Yk_q4_n12_d3_M416455 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 3510 * Yk_q4_n12_d3_M416455 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 2415 * Yk_q4_n12_d3_M416455 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 784 * Yk_q4_n12_d3_M416455 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 72566497080 * S)
    (hC6 : 7938 * Yk_q4_n12_d3_M416455 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 4725 * Yk_q4_n12_d3_M416455 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 2025 * Yk_q4_n12_d3_M416455 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 945 * Yk_q4_n12_d3_M416455 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 476 * Yk_q4_n12_d3_M416455 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 184007903310 * S)
    (hC7 : 1701 * Yk_q4_n12_d3_M416455 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 729 * Yk_q4_n12_d3_M416455 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 189 * Yk_q4_n12_d3_M416455 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 2618 * Yk_q4_n12_d3_M416455 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 14322334950 * S)
    (hC8 : 6075 * Yk_q4_n12_d3_M416455 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 945 * Yk_q4_n12_d3_M416455 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 126 * Yk_q4_n12_d3_M416455 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 1540 * Yk_q4_n12_d3_M416455 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 6160 * Yk_q4_n12_d3_M416455 12 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 71611674750 * S)
    (hC9 : 270 * Yk_q4_n12_d3_M416455 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 210 * Yk_q4_n12_d3_M416455 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 49 * Yk_q4_n12_d3_M416455 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 3978426375 * S)
    (hC10 : 153090 * Yk_q4_n12_d3_M416455 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 124740 * Yk_q4_n12_d3_M416455 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 47250 * Yk_q4_n12_d3_M416455 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 20520 * Yk_q4_n12_d3_M416455 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 7665 * Yk_q4_n12_d3_M416455 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 + 1358 * Yk_q4_n12_d3_M416455 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 10118525037390 * S)
    : False := by
  simp only [Yk_q4_n12_d3_M416455, k4_12_11_0, k4_12_11_10, k4_12_11_11, k4_12_11_12, k4_12_11_3, k4_12_11_4, k4_12_11_5, k4_12_11_6, k4_12_11_7, k4_12_11_8, k4_12_11_9, k4_12_12_0, k4_12_12_10, k4_12_12_11, k4_12_12_12, k4_12_12_3, k4_12_12_4, k4_12_12_5, k4_12_12_6, k4_12_12_7, k4_12_12_8, k4_12_12_9, k4_12_3_0, k4_12_3_10, k4_12_3_11, k4_12_3_12, k4_12_3_3, k4_12_3_4, k4_12_3_5, k4_12_3_6, k4_12_3_7, k4_12_3_8, k4_12_3_9, k4_12_4_0, k4_12_4_10, k4_12_4_11, k4_12_4_12, k4_12_4_3, k4_12_4_4, k4_12_4_5, k4_12_4_6, k4_12_4_7, k4_12_4_8, k4_12_4_9, k4_12_5_0, k4_12_5_10, k4_12_5_11, k4_12_5_12, k4_12_5_3, k4_12_5_4, k4_12_5_5, k4_12_5_6, k4_12_5_7, k4_12_5_8, k4_12_5_9, k4_12_6_0, k4_12_6_10, k4_12_6_11, k4_12_6_12, k4_12_6_3, k4_12_6_4, k4_12_6_5, k4_12_6_6, k4_12_6_7, k4_12_6_8, k4_12_6_9, k4_12_7_0, k4_12_7_10, k4_12_7_11, k4_12_7_12, k4_12_7_3, k4_12_7_4, k4_12_7_5, k4_12_7_6, k4_12_7_7, k4_12_7_8, k4_12_7_9, k4_12_8_0, k4_12_8_10, k4_12_8_11, k4_12_8_12, k4_12_8_3, k4_12_8_4, k4_12_8_5, k4_12_8_6, k4_12_8_7, k4_12_8_8, k4_12_8_9] at hC2 hC4 hC5 hC6 hC7 hC8 hC9 hC10
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 265692963646999145427415287473724017544718929953052983622) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 72405450302714795487794454861465864267306611250395959242) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 80991606049992118709774512261461367945349468054581004) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 518601014222784637379521435261374418954801226017998588) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 86313264990081044931422446676189338154128658849821332) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 549792625691788790177097967871713591722402132162800175) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 901728523482690881686382938800857546579743628237007786) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 25703005698449942226605408770639417273399185201167799) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 12989116503919628408016073834846204459837209269022261630) (Int.sub_nonpos_of_le hC9)
  have hm10 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 83016412656828888829204658963688615717634085552928315) (Int.sub_nonpos_of_le hC10)
  have heq : 45642792529535503569574476015945677934250780369746466459885131410 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 - 416454 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) hm10) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 heq
  omega

def Yk_q4_n8_d4_M585 (k : Nat) (S X4 X5 X6 X7 X8 : Int) : Int :=
  585 * (krawtchouk4 8 k 0 * S + krawtchouk4 8 k 4 * X4 + krawtchouk4 8 k 5 * X5 + krawtchouk4 8 k 6 * X6 + krawtchouk4 8 k 7 * X7 + krawtchouk4 8 k 8 * X8)
theorem rho_check_q4_n8_d4_M585_1 : (585 % 256) * (256 - (585 % 256)) = 13359 := by decide
theorem rho_check_q4_n8_d4_M585_2 : (585 % 64) * (64 - (585 % 64)) = 495 := by decide
theorem rho_check_q4_n8_d4_M585_3 : (585 % 16) * (16 - (585 % 16)) = 63 := by decide
theorem rho_check_q4_n8_d4_M585_4 : (585 % 16) * (16 - (585 % 16)) = 63 := by decide
theorem rho_check_q4_n8_d4_M585_5 : (585 % 32) * (32 - (585 % 32)) = 207 := by decide
/-- Record refutation: A_4(8, 4) <= 584 (Brouwer 596 -> 584, excluding M = 585, 5 active cuts). -/
theorem quaternary_A4_8_4_M585_infeasible
    (S X4 X5 X6 X7 X8 : Int)
    (hS : S > 0)
    (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0) (_hX8 : X8 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 = 584 * S)
    (hC1 : 35 * Yk_q4_n8_d4_M585 1 S X4 X5 X6 X7 X8 + 15 * Yk_q4_n8_d4_M585 2 S X4 X5 X6 X7 X8 + 5 * Yk_q4_n8_d4_M585 3 S X4 X5 X6 X7 X8 + Yk_q4_n8_d4_M585 4 S X4 X5 X6 X7 X8 >= 935130 * S)
    (hC2 : 135 * Yk_q4_n8_d4_M585 2 S X4 X5 X6 X7 X8 + 30 * Yk_q4_n8_d4_M585 3 S X4 X5 X6 X7 X8 + 7 * Yk_q4_n8_d4_M585 4 S X4 X5 X6 X7 X8 >= 935550 * S)
    (hC3 : 45 * Yk_q4_n8_d4_M585 2 S X4 X5 X6 X7 X8 + Yk_q4_n8_d4_M585 4 S X4 X5 X6 X7 X8 >= 71442 * S)
    (hC4 : Yk_q4_n8_d4_M585 4 S X4 X5 X6 X7 X8 >= 23814 * S)
    (hC5 : 405 * Yk_q4_n8_d4_M585 3 S X4 X5 X6 X7 X8 + 108 * Yk_q4_n8_d4_M585 4 S X4 X5 X6 X7 X8 + 85 * Yk_q4_n8_d4_M585 7 S X4 X5 X6 X7 X8 >= 18108360 * S)
    : False := by
  simp only [Yk_q4_n8_d4_M585, k4_8_1_0, k4_8_1_4, k4_8_1_5, k4_8_1_6, k4_8_1_7, k4_8_1_8, k4_8_2_0, k4_8_2_4, k4_8_2_5, k4_8_2_6, k4_8_2_7, k4_8_2_8, k4_8_3_0, k4_8_3_4, k4_8_3_5, k4_8_3_6, k4_8_3_7, k4_8_3_8, k4_8_4_0, k4_8_4_4, k4_8_4_5, k4_8_4_6, k4_8_4_7, k4_8_4_8, k4_8_7_0, k4_8_7_4, k4_8_7_5, k4_8_7_6, k4_8_7_7, k4_8_7_8] at hC1 hC2 hC3 hC4 hC5
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 510) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 28) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 144) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3) (Int.sub_nonpos_of_le hC5)
  have heq : -17901000 * (X4 + X5 + X6 + X7 + X8 - 584 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) heq
  clear hm1 hm2 hm3 hm4 hm5 heq
  omega

def Yk_q4_n9_d4_M2250 (k : Nat) (S X4 X5 X6 X7 X8 X9 : Int) : Int :=
  2250 * (krawtchouk4 9 k 0 * S + krawtchouk4 9 k 4 * X4 + krawtchouk4 9 k 5 * X5 + krawtchouk4 9 k 6 * X6 + krawtchouk4 9 k 7 * X7 + krawtchouk4 9 k 8 * X8 + krawtchouk4 9 k 9 * X9)
theorem cap_check_q4_n9_d4_M2250_2 : 4^1 * (3 * 584 * 584 + 498 * 498) - 2250 * 2250 = 22188 := by decide
theorem rho_check_q4_n9_d4_M2250_3 : (2250 % 1024) * (1024 - (2250 % 1024)) = 166044 := by decide
theorem rho_check_q4_n9_d4_M2250_4 : (2250 % 16) * (16 - (2250 % 16)) = 60 := by decide
theorem rho_check_q4_n9_d4_M2250_5 : (2250 % 4) * (4 - (2250 % 4)) = 4 := by decide
theorem rho_check_q4_n9_d4_M2250_6 : (2250 % 32) * (32 - (2250 % 32)) = 220 := by decide
/-- Record refutation: A_4(9, 4) <= 2249 (Brouwer 2314 -> 2249, excluding M = 2250, 6 active cuts). -/
theorem quaternary_A4_9_4_M2250_infeasible
    (S X4 X5 X6 X7 X8 X9 : Int)
    (hS : S > 0)
    (_hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 + X9 = 2249 * S)
    (hC1 : Yk_q4_n9_d4_M2250 5 S X4 X5 X6 X7 X8 X9 >= 0)
    (hC2 : Yk_q4_n9_d4_M2250 1 S X4 X5 X6 X7 X8 X9 <= 199692 * S)
    (hC3 : 70 * Yk_q4_n9_d4_M2250 1 S X4 X5 X6 X7 X8 X9 + 35 * Yk_q4_n9_d4_M2250 2 S X4 X5 X6 X7 X8 X9 + 15 * Yk_q4_n9_d4_M2250 3 S X4 X5 X6 X7 X8 X9 + 5 * Yk_q4_n9_d4_M2250 4 S X4 X5 X6 X7 X8 X9 + Yk_q4_n9_d4_M2250 5 S X4 X5 X6 X7 X8 X9 >= 20921544 * S)
    (hC4 : 5 * Yk_q4_n9_d4_M2250 4 S X4 X5 X6 X7 X8 X9 >= 204120 * S)
    (hC5 : Yk_q4_n9_d4_M2250 3 S X4 X5 X6 X7 X8 X9 >= 3024 * S)
    (hC6 : 162 * Yk_q4_n9_d4_M2250 4 S X4 X5 X6 X7 X8 X9 + 108 * Yk_q4_n9_d4_M2250 5 S X4 X5 X6 X7 X8 X9 + 133 * Yk_q4_n9_d4_M2250 8 S X4 X5 X6 X7 X8 X9 >= 90935460 * S)
    : False := by
  simp only [Yk_q4_n9_d4_M2250, k4_9_1_0, k4_9_1_4, k4_9_1_5, k4_9_1_6, k4_9_1_7, k4_9_1_8, k4_9_1_9, k4_9_2_0, k4_9_2_4, k4_9_2_5, k4_9_2_6, k4_9_2_7, k4_9_2_8, k4_9_2_9, k4_9_3_0, k4_9_3_4, k4_9_3_5, k4_9_3_6, k4_9_3_7, k4_9_3_8, k4_9_3_9, k4_9_4_0, k4_9_4_4, k4_9_4_5, k4_9_4_6, k4_9_4_7, k4_9_4_8, k4_9_4_9, k4_9_5_0, k4_9_5_4, k4_9_5_5, k4_9_5_6, k4_9_5_7, k4_9_5_8, k4_9_5_9, k4_9_8_0, k4_9_8_4, k4_9_8_5, k4_9_8_6, k4_9_8_7, k4_9_8_8, k4_9_8_9] at hC1 hC2 hC3 hC4 hC5 hC6
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1353586) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 22788220) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2278822) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 861840) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 6836466) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 8567) (Int.sub_nonpos_of_le hC6)
  have heq : -484534091250 * (X4 + X5 + X6 + X7 + X8 + X9 - 2249 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 heq
  omega

def Yk_q4_n11_d4_M30248 (k : Nat) (S X4 X5 X6 X7 X8 X9 X10 X11 : Int) : Int :=
  30248 * (krawtchouk4 11 k 0 * S + krawtchouk4 11 k 4 * X4 + krawtchouk4 11 k 5 * X5 + krawtchouk4 11 k 6 * X6 + krawtchouk4 11 k 7 * X7 + krawtchouk4 11 k 8 * X8 + krawtchouk4 11 k 9 * X9 + krawtchouk4 11 k 10 * X10 + krawtchouk4 11 k 11 * X11)
theorem rho_check_q4_n11_d4_M30248_1 : (30248 % 4096) * (4096 - (30248 % 4096)) = 3971520 := by decide
theorem rho_check_q4_n11_d4_M30248_2 : (30248 % 1024) * (1024 - (30248 % 1024)) = 260544 := by decide
theorem rho_check_q4_n11_d4_M30248_3 : (30248 % 64) * (64 - (30248 % 64)) = 960 := by decide
theorem rho_check_q4_n11_d4_M30248_4 : (30248 % 64) * (64 - (30248 % 64)) = 960 := by decide
theorem rho_check_q4_n11_d4_M30248_5 : (30248 % 64) * (64 - (30248 % 64)) = 960 := by decide
theorem rho_check_q4_n11_d4_M30248_6 : (30248 % 32) * (32 - (30248 % 32)) = 192 := by decide
theorem rho_check_q4_n11_d4_M30248_7 : (30248 % 16) * (16 - (30248 % 16)) = 64 := by decide
theorem rho_check_q4_n11_d4_M30248_8 : (30248 % 32) * (32 - (30248 % 32)) = 192 := by decide
/-- Record refutation: A_4(11, 4) <= 30247 (Brouwer 30427 -> 30247, excluding M = 30248, 8 active cuts). -/
theorem quaternary_A4_11_4_M30248_infeasible
    (S X4 X5 X6 X7 X8 X9 X10 X11 : Int)
    (hS : S > 0)
    (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (_hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 = 30247 * S)
    (hC1 : 4096 * 30248 * (462 * S + 7 * X4 + X5) >= 462 * (30248 * 30248 + 3971520) * S)
    (hC2 : 10206 * Yk_q4_n11_d4_M30248 2 S X4 X5 X6 X7 X8 X9 X10 X11 + 3024 * Yk_q4_n11_d4_M30248 3 S X4 X5 X6 X7 X8 X9 X10 X11 + 1323 * Yk_q4_n11_d4_M30248 4 S X4 X5 X6 X7 X8 X9 X10 X11 + 360 * Yk_q4_n11_d4_M30248 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 61 * Yk_q4_n11_d4_M30248 6 S X4 X5 X6 X7 X8 X9 X10 X11 >= 29250232704 * S)
    (hC3 : 63 * Yk_q4_n11_d4_M30248 4 S X4 X5 X6 X7 X8 X9 X10 X11 + 2 * Yk_q4_n11_d4_M30248 6 S X4 X5 X6 X7 X8 X9 X10 X11 >= 35925120 * S)
    (hC4 : 63 * Yk_q4_n11_d4_M30248 4 S X4 X5 X6 X7 X8 X9 X10 X11 + 10 * Yk_q4_n11_d4_M30248 6 S X4 X5 X6 X7 X8 X9 X10 X11 >= 76982400 * S)
    (hC5 : 1134 * Yk_q4_n11_d4_M30248 3 S X4 X5 X6 X7 X8 X9 X10 X11 + 45 * Yk_q4_n11_d4_M30248 6 S X4 X5 X6 X7 X8 X9 X10 X11 + 14 * Yk_q4_n11_d4_M30248 9 S X4 X5 X6 X7 X8 X9 X10 X11 >= 538876800 * S)
    (hC6 : 1701 * Yk_q4_n11_d4_M30248 4 S X4 X5 X6 X7 X8 X9 X10 X11 + 2835 * Yk_q4_n11_d4_M30248 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 270 * Yk_q4_n11_d4_M30248 6 S X4 X5 X6 X7 X8 X9 X10 X11 + 546 * Yk_q4_n11_d4_M30248 9 S X4 X5 X6 X7 X8 X9 X10 X11 + 560 * Yk_q4_n11_d4_M30248 10 S X4 X5 X6 X7 X8 X9 X10 X11 >= 8729804160 * S)
    (hC7 : 270 * Yk_q4_n11_d4_M30248 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 14 * Yk_q4_n11_d4_M30248 9 S X4 X5 X6 X7 X8 X9 X10 X11 + 105 * Yk_q4_n11_d4_M30248 10 S X4 X5 X6 X7 X8 X9 X10 X11 >= 484989120 * S)
    (hC8 : 5103 * Yk_q4_n11_d4_M30248 4 S X4 X5 X6 X7 X8 X9 X10 X11 + 3240 * Yk_q4_n11_d4_M30248 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 405 * Yk_q4_n11_d4_M30248 6 S X4 X5 X6 X7 X8 X9 X10 X11 + 1190 * Yk_q4_n11_d4_M30248 10 S X4 X5 X6 X7 X8 X9 X10 X11 >= 8729804160 * S)
    : False := by
  simp only [Yk_q4_n11_d4_M30248, k4_11_10_0, k4_11_10_10, k4_11_10_11, k4_11_10_4, k4_11_10_5, k4_11_10_6, k4_11_10_7, k4_11_10_8, k4_11_10_9, k4_11_2_0, k4_11_2_10, k4_11_2_11, k4_11_2_4, k4_11_2_5, k4_11_2_6, k4_11_2_7, k4_11_2_8, k4_11_2_9, k4_11_3_0, k4_11_3_10, k4_11_3_11, k4_11_3_4, k4_11_3_5, k4_11_3_6, k4_11_3_7, k4_11_3_8, k4_11_3_9, k4_11_4_0, k4_11_4_10, k4_11_4_11, k4_11_4_4, k4_11_4_5, k4_11_4_6, k4_11_4_7, k4_11_4_8, k4_11_4_9, k4_11_5_0, k4_11_5_10, k4_11_5_11, k4_11_5_4, k4_11_5_5, k4_11_5_6, k4_11_5_7, k4_11_5_8, k4_11_5_9, k4_11_6_0, k4_11_6_10, k4_11_6_11, k4_11_6_4, k4_11_6_5, k4_11_6_6, k4_11_6_7, k4_11_6_8, k4_11_6_9, k4_11_9_0, k4_11_9_10, k4_11_9_11, k4_11_9_4, k4_11_9_5, k4_11_9_6, k4_11_9_7, k4_11_9_8, k4_11_9_9] at hC2 hC3 hC4 hC5 hC6 hC7 hC8
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 102699475811100) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 362255646600) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 217353387960) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 24353239602096) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2656541408400) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 364044575475) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 751345044800) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 73077256350) (Int.sub_nonpos_of_le hC8)
  have heq : 287036707646425198896 * (X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 - 30247 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 heq
  omega

def Yk_q4_n12_d4_M108506 (k : Nat) (S X4 X5 X6 X7 X8 X9 X10 X11 X12 : Int) : Int :=
  108506 * (krawtchouk4 12 k 0 * S + krawtchouk4 12 k 4 * X4 + krawtchouk4 12 k 5 * X5 + krawtchouk4 12 k 6 * X6 + krawtchouk4 12 k 7 * X7 + krawtchouk4 12 k 8 * X8 + krawtchouk4 12 k 9 * X9 + krawtchouk4 12 k 10 * X10 + krawtchouk4 12 k 11 * X11 + krawtchouk4 12 k 12 * X12)
theorem rho_check_q4_n12_d4_M108506_2 : (108506 % 16384) * (16384 - (108506 % 16384)) = 63068764 := by decide
theorem rho_check_q4_n12_d4_M108506_3 : (108506 % 256) * (256 - (108506 % 256)) = 8284 := by decide
theorem rho_check_q4_n12_d4_M108506_4 : (108506 % 64) * (64 - (108506 % 64)) = 988 := by decide
theorem rho_check_q4_n12_d4_M108506_5 : (108506 % 256) * (256 - (108506 % 256)) = 8284 := by decide
theorem rho_check_q4_n12_d4_M108506_6 : (108506 % 128) * (128 - (108506 % 128)) = 3420 := by decide
theorem rho_check_q4_n12_d4_M108506_7 : (108506 % 32) * (32 - (108506 % 32)) = 156 := by decide
theorem rho_check_q4_n12_d4_M108506_8 : (108506 % 8) * (8 - (108506 % 8)) = 12 := by decide
theorem rho_check_q4_n12_d4_M108506_9 : (108506 % 64) * (64 - (108506 % 64)) = 988 := by decide
/-- Record refutation: A_4(12, 4) <= 108505 (Brouwer 109226 -> 108505, excluding M = 108506, 9 active cuts). -/
theorem quaternary_A4_12_4_M108506_infeasible
    (S X4 X5 X6 X7 X8 X9 X10 X11 X12 : Int)
    (hS : S > 0)
    (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (_hX10 : X10 >= 0) (hX11 : X11 >= 0) (hX12 : X12 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 = 108505 * S)
    (hC1 : Yk_q4_n12_d4_M108506 7 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 0)
    (hC2 : 16384 * 108506 * (792 * S + 8 * X4 + X5) >= 792 * (108506 * 108506 + 63068764) * S)
    (hC3 : 3402 * Yk_q4_n12_d4_M108506 3 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 504 * Yk_q4_n12_d4_M108506 4 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 630 * Yk_q4_n12_d4_M108506 5 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 60 * Yk_q4_n12_d4_M108506 6 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 25 * Yk_q4_n12_d4_M108506 7 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 7971527520 * S)
    (hC4 : 42 * Yk_q4_n12_d4_M108506 4 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 5 * Yk_q4_n12_d4_M108506 6 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 79227720 * S)
    (hC5 : 612360 * Yk_q4_n12_d4_M108506 2 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 10206 * Yk_q4_n12_d4_M108506 3 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 80136 * Yk_q4_n12_d4_M108506 4 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 28350 * Yk_q4_n12_d4_M108506 5 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 6120 * Yk_q4_n12_d4_M108506 6 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 1295 * Yk_q4_n12_d4_M108506 7 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 502206233760 * S)
    (hC6 : 51030 * Yk_q4_n12_d4_M108506 2 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 23436 * Yk_q4_n12_d4_M108506 4 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 6930 * Yk_q4_n12_d4_M108506 5 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 1395 * Yk_q4_n12_d4_M108506 6 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 350 * Yk_q4_n12_d4_M108506 7 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 103666424400 * S)
    (hC7 : 21 * Yk_q4_n12_d4_M108506 5 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 38 * Yk_q4_n12_d4_M108506 6 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 7 * Yk_q4_n12_d4_M108506 7 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 210161952 * S)
    (hC8 : 81 * Yk_q4_n12_d4_M108506 6 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 154 * Yk_q4_n12_d4_M108506 11 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 654735312 * S)
    (hC9 : 2268 * Yk_q4_n12_d4_M108506 4 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 2835 * Yk_q4_n12_d4_M108506 5 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 405 * Yk_q4_n12_d4_M108506 6 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 420 * Yk_q4_n12_d4_M108506 7 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 630 * Yk_q4_n12_d4_M108506 10 S X4 X5 X6 X7 X8 X9 X10 X11 X12 + 770 * Yk_q4_n12_d4_M108506 11 S X4 X5 X6 X7 X8 X9 X10 X11 X12 >= 89844234480 * S)
    : False := by
  simp only [Yk_q4_n12_d4_M108506, k4_12_10_0, k4_12_10_10, k4_12_10_11, k4_12_10_12, k4_12_10_4, k4_12_10_5, k4_12_10_6, k4_12_10_7, k4_12_10_8, k4_12_10_9, k4_12_11_0, k4_12_11_10, k4_12_11_11, k4_12_11_12, k4_12_11_4, k4_12_11_5, k4_12_11_6, k4_12_11_7, k4_12_11_8, k4_12_11_9, k4_12_2_0, k4_12_2_10, k4_12_2_11, k4_12_2_12, k4_12_2_4, k4_12_2_5, k4_12_2_6, k4_12_2_7, k4_12_2_8, k4_12_2_9, k4_12_3_0, k4_12_3_10, k4_12_3_11, k4_12_3_12, k4_12_3_4, k4_12_3_5, k4_12_3_6, k4_12_3_7, k4_12_3_8, k4_12_3_9, k4_12_4_0, k4_12_4_10, k4_12_4_11, k4_12_4_12, k4_12_4_4, k4_12_4_5, k4_12_4_6, k4_12_4_7, k4_12_4_8, k4_12_4_9, k4_12_5_0, k4_12_5_10, k4_12_5_11, k4_12_5_12, k4_12_5_4, k4_12_5_5, k4_12_5_6, k4_12_5_7, k4_12_5_8, k4_12_5_9, k4_12_6_0, k4_12_6_10, k4_12_6_11, k4_12_6_12, k4_12_6_4, k4_12_6_5, k4_12_6_6, k4_12_6_7, k4_12_6_8, k4_12_6_9, k4_12_7_0, k4_12_7_10, k4_12_7_11, k4_12_7_12, k4_12_7_4, k4_12_7_5, k4_12_7_6, k4_12_7_7, k4_12_7_8, k4_12_7_9] at hC1 hC3 hC4 hC5 hC6 hC7 hC8 hC9
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 910956019629332561756257504034518423496929974720) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 835792383459183833868020628541798178804171416920) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 18717118562520400550140724697069699402497439360) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 381435601411453240822922016783035396855027347296) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 25718203472647364788698807225240113634124800) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 723224006976387158456465170483027330624577820) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 299392609339781544159584628057214966734374360255) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 4522686057657790397546156627188963410624389760) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3979963730723215029165454677768516139672754880) (Int.sub_nonpos_of_le hC9)
  have heq : 13059142432810455429414435517433427464548006261470917520 * (X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 - 108505 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 heq
  omega

def Yk_q4_n11_d5_M6214 (k : Nat) (S X5 X6 X7 X8 X9 X10 X11 : Int) : Int :=
  6214 * (krawtchouk4 11 k 0 * S + krawtchouk4 11 k 5 * X5 + krawtchouk4 11 k 6 * X6 + krawtchouk4 11 k 7 * X7 + krawtchouk4 11 k 8 * X8 + krawtchouk4 11 k 9 * X9 + krawtchouk4 11 k 10 * X10 + krawtchouk4 11 k 11 * X11)
theorem rho_check_q4_n11_d5_M6214_2 : (6214 % 1024) * (1024 - (6214 % 1024)) = 66780 := by decide
theorem rho_check_q4_n11_d5_M6214_3 : (6214 % 256) * (256 - (6214 % 256)) = 13020 := by decide
theorem rho_check_q4_n11_d5_M6214_4 : (6214 % 256) * (256 - (6214 % 256)) = 13020 := by decide
theorem rho_check_q4_n11_d5_M6214_5 : (6214 % 4) * (4 - (6214 % 4)) = 4 := by decide
theorem rho_check_q4_n11_d5_M6214_6 : (6214 % 4) * (4 - (6214 % 4)) = 4 := by decide
theorem rho_check_q4_n11_d5_M6214_7 : (6214 % 16) * (16 - (6214 % 16)) = 60 := by decide
/-- Record refutation: A_4(11, 5) <= 6213 (Brouwer 6241 -> 6213, excluding M = 6214, 7 active cuts). -/
theorem quaternary_A4_11_5_M6214_infeasible
    (S X5 X6 X7 X8 X9 X10 X11 : Int)
    (hS : S > 0)
    (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (_hX11 : X11 >= 0)
    (hsum : X5 + X6 + X7 + X8 + X9 + X10 + X11 = 6213 * S)
    (hC1 : Yk_q4_n11_d5_M6214 5 S X5 X6 X7 X8 X9 X10 X11 >= 0)
    (hC2 : 210 * Yk_q4_n11_d5_M6214 1 S X5 X6 X7 X8 X9 X10 X11 + 84 * Yk_q4_n11_d5_M6214 2 S X5 X6 X7 X8 X9 X10 X11 + 28 * Yk_q4_n11_d5_M6214 3 S X5 X6 X7 X8 X9 X10 X11 + 7 * Yk_q4_n11_d5_M6214 4 S X5 X6 X7 X8 X9 X10 X11 + Yk_q4_n11_d5_M6214 5 S X5 X6 X7 X8 X9 X10 X11 >= 30852360 * S)
    (hC3 : 2268 * Yk_q4_n11_d5_M6214 2 S X5 X6 X7 X8 X9 X10 X11 + 504 * Yk_q4_n11_d5_M6214 3 S X5 X6 X7 X8 X9 X10 X11 + 147 * Yk_q4_n11_d5_M6214 4 S X5 X6 X7 X8 X9 X10 X11 + 20 * Yk_q4_n11_d5_M6214 5 S X5 X6 X7 X8 X9 X10 X11 >= 487234440 * S)
    (hC4 : 27 * Yk_q4_n11_d5_M6214 4 S X5 X6 X7 X8 X9 X10 X11 + 5 * Yk_q4_n11_d5_M6214 8 S X5 X6 X7 X8 X9 X10 X11 >= 313222140 * S)
    (hC5 : Yk_q4_n11_d5_M6214 3 S X5 X6 X7 X8 X9 X10 X11 >= 5940 * S)
    (hC6 : Yk_q4_n11_d5_M6214 11 S X5 X6 X7 X8 X9 X10 X11 >= 236196 * S)
    (hC7 : 15309 * Yk_q4_n11_d5_M6214 4 S X5 X6 X7 X8 X9 X10 X11 + 4860 * Yk_q4_n11_d5_M6214 5 S X5 X6 X7 X8 X9 X10 X11 + 6160 * Yk_q4_n11_d5_M6214 11 S X5 X6 X7 X8 X9 X10 X11 >= 8184191400 * S)
    : False := by
  simp only [Yk_q4_n11_d5_M6214, k4_11_11_0, k4_11_11_10, k4_11_11_11, k4_11_11_5, k4_11_11_6, k4_11_11_7, k4_11_11_8, k4_11_11_9, k4_11_1_0, k4_11_1_10, k4_11_1_11, k4_11_1_5, k4_11_1_6, k4_11_1_7, k4_11_1_8, k4_11_1_9, k4_11_2_0, k4_11_2_10, k4_11_2_11, k4_11_2_5, k4_11_2_6, k4_11_2_7, k4_11_2_8, k4_11_2_9, k4_11_3_0, k4_11_3_10, k4_11_3_11, k4_11_3_5, k4_11_3_6, k4_11_3_7, k4_11_3_8, k4_11_3_9, k4_11_4_0, k4_11_4_10, k4_11_4_11, k4_11_4_5, k4_11_4_6, k4_11_4_7, k4_11_4_8, k4_11_4_9, k4_11_5_0, k4_11_5_10, k4_11_5_11, k4_11_5_5, k4_11_5_6, k4_11_5_7, k4_11_5_8, k4_11_5_9, k4_11_8_0, k4_11_8_10, k4_11_8_11, k4_11_8_5, k4_11_8_6, k4_11_8_7, k4_11_8_8, k4_11_8_9] at hC1 hC2 hC3 hC4 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 20626506723380) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 40062318120810) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 439641351120) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3115958076063) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 619729439572530) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 46392942541050) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 17760598380) (Int.sub_nonpos_of_le hC7)
  have heq : -91487195122595303850 * (X5 + X6 + X7 + X8 + X9 + X10 + X11 - 6213 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 heq
  omega

def Yk_q4_n12_d5_M20767 (k : Nat) (S X5 X6 X7 X8 X9 X10 X11 X12 : Int) : Int :=
  20767 * (krawtchouk4 12 k 0 * S + krawtchouk4 12 k 5 * X5 + krawtchouk4 12 k 6 * X6 + krawtchouk4 12 k 7 * X7 + krawtchouk4 12 k 8 * X8 + krawtchouk4 12 k 9 * X9 + krawtchouk4 12 k 10 * X10 + krawtchouk4 12 k 11 * X11 + krawtchouk4 12 k 12 * X12)
theorem floor_check_q4_n12_d5_M20767_1 : 243 * choose 12 5 = 192456 := by decide
theorem floor_check_q4_n12_d5_M20767_2 : 19683 * choose 12 9 = 4330260 := by decide
theorem floor_check_q4_n12_d5_M20767_3 : 531441 * choose 12 12 = 531441 := by decide
theorem rho_check_q4_n12_d5_M20767_4 : (20767 % 1024) * (1024 - (20767 % 1024)) = 211519 := by decide
theorem rho_check_q4_n12_d5_M20767_5 : (20767 % 64) * (64 - (20767 % 64)) = 1023 := by decide
theorem rho_check_q4_n12_d5_M20767_6 : (20767 % 64) * (64 - (20767 % 64)) = 1023 := by decide
theorem rho_check_q4_n12_d5_M20767_7 : (20767 % 256) * (256 - (20767 % 256)) = 6975 := by decide
theorem rho_check_q4_n12_d5_M20767_8 : (20767 % 4096) * (4096 - (20767 % 4096)) = 1093183 := by decide
/-- Record refutation: A_4(12, 5) <= 20766 (Brouwer 20852 -> 20766, excluding M = 20767, 8 active cuts). -/
theorem quaternary_A4_12_5_M20767_infeasible
    (S X5 X6 X7 X8 X9 X10 X11 X12 : Int)
    (hS : S > 0)
    (hX5 : X5 >= 0) (_hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0) (hX12 : X12 >= 0)
    (hsum : X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 = 20766 * S)
    (hC1 : Yk_q4_n12_d5_M20767 5 S X5 X6 X7 X8 X9 X10 X11 X12 >= 192456 * S)
    (hC2 : Yk_q4_n12_d5_M20767 9 S X5 X6 X7 X8 X9 X10 X11 X12 >= 4330260 * S)
    (hC3 : Yk_q4_n12_d5_M20767 12 S X5 X6 X7 X8 X9 X10 X11 X12 >= 531441 * S)
    (hC4 : 17010 * Yk_q4_n12_d5_M20767 2 S X5 X6 X7 X8 X9 X10 X11 X12 + 4536 * Yk_q4_n12_d5_M20767 3 S X5 X6 X7 X8 X9 X10 X11 X12 + 1764 * Yk_q4_n12_d5_M20767 4 S X5 X6 X7 X8 X9 X10 X11 X12 + 420 * Yk_q4_n12_d5_M20767 5 S X5 X6 X7 X8 X9 X10 X11 X12 + 61 * Yk_q4_n12_d5_M20767 6 S X5 X6 X7 X8 X9 X10 X11 X12 >= 47492784108 * S)
    (hC5 : 42 * Yk_q4_n12_d5_M20767 4 S X5 X6 X7 X8 X9 X10 X11 X12 + Yk_q4_n12_d5_M20767 6 S X5 X6 X7 X8 X9 X10 X11 X12 >= 38282706 * S)
    (hC6 : 42 * Yk_q4_n12_d5_M20767 4 S X5 X6 X7 X8 X9 X10 X11 X12 + 5 * Yk_q4_n12_d5_M20767 6 S X5 X6 X7 X8 X9 X10 X11 X12 >= 82034370 * S)
    (hC7 : 10206 * Yk_q4_n12_d5_M20767 3 S X5 X6 X7 X8 X9 X10 X11 X12 + 405 * Yk_q4_n12_d5_M20767 6 S X5 X6 X7 X8 X9 X10 X11 X12 + 126 * Yk_q4_n12_d5_M20767 9 S X5 X6 X7 X8 X9 X10 X11 X12 + 770 * Yk_q4_n12_d5_M20767 12 S X5 X6 X7 X8 X9 X10 X11 X12 >= 35237490750 * S)
    (hC8 : 4096 * 20767 * (924 * S + 7 * X5 + X6) >= 924 * (20767 * 20767 + 1093183) * S)
    : False := by
  simp only [Yk_q4_n12_d5_M20767, k4_12_12_0, k4_12_12_10, k4_12_12_11, k4_12_12_12, k4_12_12_5, k4_12_12_6, k4_12_12_7, k4_12_12_8, k4_12_12_9, k4_12_2_0, k4_12_2_10, k4_12_2_11, k4_12_2_12, k4_12_2_5, k4_12_2_6, k4_12_2_7, k4_12_2_8, k4_12_2_9, k4_12_3_0, k4_12_3_10, k4_12_3_11, k4_12_3_12, k4_12_3_5, k4_12_3_6, k4_12_3_7, k4_12_3_8, k4_12_3_9, k4_12_4_0, k4_12_4_10, k4_12_4_11, k4_12_4_12, k4_12_4_5, k4_12_4_6, k4_12_4_7, k4_12_4_8, k4_12_4_9, k4_12_5_0, k4_12_5_10, k4_12_5_11, k4_12_5_12, k4_12_5_5, k4_12_5_6, k4_12_5_7, k4_12_5_8, k4_12_5_9, k4_12_6_0, k4_12_6_10, k4_12_6_11, k4_12_6_12, k4_12_6_5, k4_12_6_6, k4_12_6_7, k4_12_6_8, k4_12_6_9, k4_12_9_0, k4_12_9_10, k4_12_9_11, k4_12_9_12, k4_12_9_5, k4_12_9_6, k4_12_9_7, k4_12_9_8, k4_12_9_9] at hC1 hC2 hC3 hC4 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 250210831815) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 251140050) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 36342755680) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 58120983) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 5334214662) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 6871191768) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 69043590) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 18308109645) (Int.sub_nonpos_of_le hC8)
  have heq : 65057376403277820 * (X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 - 20766 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 heq
  omega

/-! ## Part V: All 10 Quinary Code Record-Breaking Farkas Refutations -/

def Yk_q5_n7_d3_M2240 (k : Nat) (S X3 X4 X5 X6 X7 : Int) : Int :=
  2240 * (krawtchouk5 7 k 0 * S + krawtchouk5 7 k 3 * X3 + krawtchouk5 7 k 4 * X4 + krawtchouk5 7 k 5 * X5 + krawtchouk5 7 k 6 * X6 + krawtchouk5 7 k 7 * X7)
theorem rho_check_q5_n7_d3_M2240_3 : (2240 % 625) * (625 - (2240 % 625)) = 94900 := by decide
theorem rho_check_q5_n7_d3_M2240_4 : (2240 % 25) * (25 - (2240 % 25)) = 150 := by decide
theorem rho_check_q5_n7_d3_M2240_5 : (2240 % 25) * (25 - (2240 % 25)) = 150 := by decide
/-- Record refutation: A_5(7, 3) <= 2239 (Brouwer 2291 -> 2239, excluding M = 2240, 5 active cuts). -/
theorem quinary_A5_7_3_M2240_infeasible
    (S X3 X4 X5 X6 X7 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 = 2239 * S)
    (hC1 : Yk_q5_n7_d3_M2240 4 S X3 X4 X5 X6 X7 >= 0)
    (hC2 : Yk_q5_n7_d3_M2240 7 S X3 X4 X5 X6 X7 >= 0)
    (hC3 : 625 * 2240 * (35 * S + X3) >= 35 * (2240 * 2240 + 94900) * S)
    (hC4 : 40 * Yk_q5_n7_d3_M2240 2 S X3 X4 X5 X6 X7 + 3 * Yk_q5_n7_d3_M2240 4 S X3 X4 X5 X6 X7 >= 252000 * S)
    (hC5 : 64 * Yk_q5_n7_d3_M2240 3 S X3 X4 X5 X6 X7 + 16 * Yk_q5_n7_d3_M2240 4 S X3 X4 X5 X6 X7 + 35 * Yk_q5_n7_d3_M2240 7 S X3 X4 X5 X6 X7 >= 5376000 * S)
    : False := by
  simp only [Yk_q5_n7_d3_M2240, k5_7_2_0, k5_7_2_3, k5_7_2_4, k5_7_2_5, k5_7_2_6, k5_7_2_7, k5_7_3_0, k5_7_3_3, k5_7_3_4, k5_7_3_5, k5_7_3_6, k5_7_3_7, k5_7_4_0, k5_7_4_3, k5_7_4_4, k5_7_4_5, k5_7_4_6, k5_7_4_7, k5_7_7_0, k5_7_7_3, k5_7_7_4, k5_7_7_5, k5_7_7_6, k5_7_7_7] at hC1 hC2 hC4 hC5
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 56) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 145) (Int.neg_nonpos_of_nonneg hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 160) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 8) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 5) (Int.sub_nonpos_of_le hC5)
  have heq : 1792000 * (X3 + X4 + X5 + X6 + X7 - 2239 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) heq
  clear hm1 hm2 hm3 hm4 hm5 heq
  omega

def Yk_q5_n8_d3_M9588 (k : Nat) (S X3 X4 X5 X6 X7 X8 : Int) : Int :=
  9588 * (krawtchouk5 8 k 0 * S + krawtchouk5 8 k 3 * X3 + krawtchouk5 8 k 4 * X4 + krawtchouk5 8 k 5 * X5 + krawtchouk5 8 k 6 * X6 + krawtchouk5 8 k 7 * X7 + krawtchouk5 8 k 8 * X8)
theorem rho_check_q5_n8_d3_M9588_1 : (9588 % 5) * (5 - (9588 % 5)) = 6 := by decide
theorem rho_check_q5_n8_d3_M9588_2 : (9588 % 3125) * (3125 - (9588 % 3125)) = 620256 := by decide
theorem rho_check_q5_n8_d3_M9588_3 : (9588 % 625) * (625 - (9588 % 625)) = 87756 := by decide
theorem rho_check_q5_n8_d3_M9588_4 : (9588 % 125) * (125 - (9588 % 125)) = 3256 := by decide
theorem rho_check_q5_n8_d3_M9588_5 : (9588 % 25) * (25 - (9588 % 25)) = 156 := by decide
theorem rho_check_q5_n8_d3_M9588_6 : (9588 % 25) * (25 - (9588 % 25)) = 156 := by decide
/-- Record refutation: A_5(8, 3) <= 9587 (Brouwer 9672 -> 9587, excluding M = 9588, 6 active cuts). -/
theorem quinary_A5_8_3_M9588_infeasible
    (S X3 X4 X5 X6 X7 X8 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (_hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 = 9587 * S)
    (hC1 : Yk_q5_n8_d3_M9588 8 S X3 X4 X5 X6 X7 X8 >= 98304 * S)
    (hC2 : 3125 * 9588 * (56 * S + X3) >= 56 * (9588 * 9588 + 620256) * S)
    (hC3 : 1280 * Yk_q5_n8_d3_M9588 2 S X3 X4 X5 X6 X7 X8 + 480 * Yk_q5_n8_d3_M9588 3 S X3 X4 X5 X6 X7 X8 + 208 * Yk_q5_n8_d3_M9588 4 S X3 X4 X5 X6 X7 X8 + 51 * Yk_q5_n8_d3_M9588 5 S X3 X4 X5 X6 X7 X8 >= 1258070016 * S)
    (hC4 : 160 * Yk_q5_n8_d3_M9588 3 S X3 X4 X5 X6 X7 X8 + 32 * Yk_q5_n8_d3_M9588 4 S X3 X4 X5 X6 X7 X8 + 11 * Yk_q5_n8_d3_M9588 5 S X3 X4 X5 X6 X7 X8 >= 46678016 * S)
    (hC5 : 3 * Yk_q5_n8_d3_M9588 5 S X3 X4 X5 X6 X7 X8 >= 1118208 * S)
    (hC6 : 64 * Yk_q5_n8_d3_M9588 4 S X3 X4 X5 X6 X7 X8 + 35 * Yk_q5_n8_d3_M9588 8 S X3 X4 X5 X6 X7 X8 >= 22364160 * S)
    : False := by
  simp only [Yk_q5_n8_d3_M9588, k5_8_2_0, k5_8_2_3, k5_8_2_4, k5_8_2_5, k5_8_2_6, k5_8_2_7, k5_8_2_8, k5_8_3_0, k5_8_3_3, k5_8_3_4, k5_8_3_5, k5_8_3_6, k5_8_3_7, k5_8_3_8, k5_8_4_0, k5_8_4_3, k5_8_4_4, k5_8_4_5, k5_8_4_6, k5_8_4_7, k5_8_4_8, k5_8_5_0, k5_8_5_3, k5_8_5_4, k5_8_5_5, k5_8_5_6, k5_8_5_7, k5_8_5_8, k5_8_8_0, k5_8_8_3, k5_8_8_4, k5_8_8_5, k5_8_8_6, k5_8_8_7, k5_8_8_8] at hC1 hC3 hC4 hC5 hC6
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 88927090) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 68951040) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 179560) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1185096) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 23247035) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2055962) (Int.sub_nonpos_of_le hC6)
  have heq : 4627720100412 * (X3 + X4 + X5 + X6 + X7 + X8 - 9587 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 heq
  omega

def Yk_q5_n9_d3_M43576 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 : Int) : Int :=
  43576 * (krawtchouk5 9 k 0 * S + krawtchouk5 9 k 3 * X3 + krawtchouk5 9 k 4 * X4 + krawtchouk5 9 k 5 * X5 + krawtchouk5 9 k 6 * X6 + krawtchouk5 9 k 7 * X7 + krawtchouk5 9 k 8 * X8 + krawtchouk5 9 k 9 * X9)
theorem floor_check_q5_n9_d3_M43576_1 : 1024 * choose 9 5 = 129024 := by decide
theorem floor_check_q5_n9_d3_M43576_2 : 4096 * choose 9 6 = 344064 := by decide
theorem floor_check_q5_n9_d3_M43576_3 : 262144 * choose 9 9 = 262144 := by decide
theorem rho_check_q5_n9_d3_M43576_4 : (43576 % 15625) * (15625 - (43576 % 15625)) = 40663474 := by decide
theorem rho_check_q5_n9_d3_M43576_5 : (43576 % 3125) * (3125 - (43576 % 3125)) = 513474 := by decide
theorem rho_check_q5_n9_d3_M43576_6 : (43576 % 125) * (125 - (43576 % 125)) = 3724 := by decide
theorem rho_check_q5_n9_d3_M43576_7 : (43576 % 625) * (625 - (43576 % 625)) = 78474 := by decide
/-- Record refutation: A_5(9, 3) <= 43575 (Brouwer 44642 -> 43575, excluding M = 43576, 7 active cuts). -/
theorem quinary_A5_9_3_M43576_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0) (_hX8 : X8 >= 0) (_hX9 : X9 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 = 43575 * S)
    (hC1 : Yk_q5_n9_d3_M43576 5 S X3 X4 X5 X6 X7 X8 X9 >= 129024 * S)
    (hC2 : Yk_q5_n9_d3_M43576 6 S X3 X4 X5 X6 X7 X8 X9 >= 344064 * S)
    (hC3 : Yk_q5_n9_d3_M43576 9 S X3 X4 X5 X6 X7 X8 X9 >= 262144 * S)
    (hC4 : 15625 * 43576 * (84 * S + X3) >= 84 * (43576 * 43576 + 40663474) * S)
    (hC5 : 8960 * Yk_q5_n9_d3_M43576 2 S X3 X4 X5 X6 X7 X8 X9 + 3840 * Yk_q5_n9_d3_M43576 3 S X3 X4 X5 X6 X7 X8 X9 + 2080 * Yk_q5_n9_d3_M43576 4 S X3 X4 X5 X6 X7 X8 X9 + 816 * Yk_q5_n9_d3_M43576 5 S X3 X4 X5 X6 X7 X8 X9 + 205 * Yk_q5_n9_d3_M43576 6 S X3 X4 X5 X6 X7 X8 X9 >= 44166979584 * S)
    (hC6 : 80 * Yk_q5_n9_d3_M43576 4 S X3 X4 X5 X6 X7 X8 X9 + 8 * Yk_q5_n9_d3_M43576 5 S X3 X4 X5 X6 X7 X8 X9 + 5 * Yk_q5_n9_d3_M43576 6 S X3 X4 X5 X6 X7 X8 X9 >= 160161792 * S)
    (hC7 : 160 * Yk_q5_n9_d3_M43576 3 S X3 X4 X5 X6 X7 X8 X9 + 40 * Yk_q5_n9_d3_M43576 4 S X3 X4 X5 X6 X7 X8 X9 + 22 * Yk_q5_n9_d3_M43576 5 S X3 X4 X5 X6 X7 X8 X9 + 5 * Yk_q5_n9_d3_M43576 6 S X3 X4 X5 X6 X7 X8 X9 >= 843752448 * S)
    : False := by
  simp only [Yk_q5_n9_d3_M43576, k5_9_2_0, k5_9_2_3, k5_9_2_4, k5_9_2_5, k5_9_2_6, k5_9_2_7, k5_9_2_8, k5_9_2_9, k5_9_3_0, k5_9_3_3, k5_9_3_4, k5_9_3_5, k5_9_3_6, k5_9_3_7, k5_9_3_8, k5_9_3_9, k5_9_4_0, k5_9_4_3, k5_9_4_4, k5_9_4_5, k5_9_4_6, k5_9_4_7, k5_9_4_8, k5_9_4_9, k5_9_5_0, k5_9_5_3, k5_9_5_4, k5_9_5_5, k5_9_5_6, k5_9_5_7, k5_9_5_8, k5_9_5_9, k5_9_6_0, k5_9_6_3, k5_9_6_4, k5_9_6_5, k5_9_6_6, k5_9_6_7, k5_9_6_8, k5_9_6_9, k5_9_9_0, k5_9_9_3, k5_9_9_4, k5_9_9_5, k5_9_9_6, k5_9_9_7, k5_9_9_8, k5_9_9_9] at hC1 hC2 hC3 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 68592) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 31695) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 71680) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 26880) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 15) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1246) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 760) (Int.sub_nonpos_of_le hC7)
  have heq : 10932346880 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 - 43575 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 heq
  omega

def Yk_q5_n10_d3_M209888 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 : Int) : Int :=
  209888 * (krawtchouk5 10 k 0 * S + krawtchouk5 10 k 3 * X3 + krawtchouk5 10 k 4 * X4 + krawtchouk5 10 k 5 * X5 + krawtchouk5 10 k 6 * X6 + krawtchouk5 10 k 7 * X7 + krawtchouk5 10 k 8 * X8 + krawtchouk5 10 k 9 * X9 + krawtchouk5 10 k 10 * X10)
theorem rho_check_q5_n10_d3_M209888_1 : (209888 % 78125) * (78125 - (209888 % 78125)) = 1313433706 := by decide
theorem rho_check_q5_n10_d3_M209888_2 : (209888 % 25) * (25 - (209888 % 25)) = 156 := by decide
theorem rho_check_q5_n10_d3_M209888_3 : (209888 % 15625) * (15625 - (209888 % 15625)) = 59933706 := by decide
theorem rho_check_q5_n10_d3_M209888_4 : (209888 % 25) * (25 - (209888 % 25)) = 156 := by decide
theorem rho_check_q5_n10_d3_M209888_5 : (209888 % 625) * (625 - (209888 % 625)) = 57456 := by decide
theorem rho_check_q5_n10_d3_M209888_6 : (209888 % 25) * (25 - (209888 % 25)) = 156 := by decide
theorem rho_check_q5_n10_d3_M209888_7 : (209888 % 25) * (25 - (209888 % 25)) = 156 := by decide
theorem rho_check_q5_n10_d3_M209888_8 : (209888 % 625) * (625 - (209888 % 625)) = 57456 := by decide
/-- Record refutation: A_5(10, 3) <= 209887 (Brouwer 217013 -> 209887, excluding M = 209888, 8 active cuts). -/
theorem quinary_A5_10_3_M209888_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 : Int)
    (hS : S > 0)
    (hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (_hX10 : X10 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 = 209887 * S)
    (hC1 : 78125 * 209888 * (120 * S + X3) >= 120 * (209888 * 209888 + 1313433706) * S)
    (hC2 : 8 * Yk_q5_n10_d3_M209888 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 7 * Yk_q5_n10_d3_M209888 7 S X3 X4 X5 X6 X7 X8 X9 X10 >= 134184960 * S)
    (hC3 : 15625 * 209888 * (491520 * S + 4096 * X3 + X7 + 8 * X8 + 36 * X9 + 120 * X10) >= 491520 * (209888 * 209888 + 59933706) * S)
    (hC4 : 2 * Yk_q5_n10_d3_M209888 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 3 * Yk_q5_n10_d3_M209888 6 S X3 X4 X5 X6 X7 X8 X9 X10 >= 20127744 * S)
    (hC5 : 112 * Yk_q5_n10_d3_M209888 3 S X3 X4 X5 X6 X7 X8 X9 X10 + 216 * Yk_q5_n10_d3_M209888 4 S X3 X4 X5 X6 X7 X8 X9 X10 + 55 * Yk_q5_n10_d3_M209888 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 31 * Yk_q5_n10_d3_M209888 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 7 * Yk_q5_n10_d3_M209888 7 S X3 X4 X5 X6 X7 X8 X9 X10 >= 6177669120 * S)
    (hC6 : 128 * Yk_q5_n10_d3_M209888 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 63 * Yk_q5_n10_d3_M209888 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 644087808 * S)
    (hC7 : 128 * Yk_q5_n10_d3_M209888 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 112 * Yk_q5_n10_d3_M209888 7 S X3 X4 X5 X6 X7 X8 X9 X10 + 315 * Yk_q5_n10_d3_M209888 10 S X3 X4 X5 X6 X7 X8 X9 X10 >= 4293918720 * S)
    (hC8 : 2688 * Yk_q5_n10_d3_M209888 3 S X3 X4 X5 X6 X7 X8 X9 X10 + 704 * Yk_q5_n10_d3_M209888 4 S X3 X4 X5 X6 X7 X8 X9 X10 + 760 * Yk_q5_n10_d3_M209888 5 S X3 X4 X5 X6 X7 X8 X9 X10 + 184 * Yk_q5_n10_d3_M209888 6 S X3 X4 X5 X6 X7 X8 X9 X10 + 63 * Yk_q5_n10_d3_M209888 7 S X3 X4 X5 X6 X7 X8 X9 X10 >= 49421352960 * S)
    : False := by
  simp only [Yk_q5_n10_d3_M209888, k5_10_10_0, k5_10_10_10, k5_10_10_3, k5_10_10_4, k5_10_10_5, k5_10_10_6, k5_10_10_7, k5_10_10_8, k5_10_10_9, k5_10_3_0, k5_10_3_10, k5_10_3_3, k5_10_3_4, k5_10_3_5, k5_10_3_6, k5_10_3_7, k5_10_3_8, k5_10_3_9, k5_10_4_0, k5_10_4_10, k5_10_4_3, k5_10_4_4, k5_10_4_5, k5_10_4_6, k5_10_4_7, k5_10_4_8, k5_10_4_9, k5_10_5_0, k5_10_5_10, k5_10_5_3, k5_10_5_4, k5_10_5_5, k5_10_5_6, k5_10_5_7, k5_10_5_8, k5_10_5_9, k5_10_6_0, k5_10_6_10, k5_10_6_3, k5_10_6_4, k5_10_6_5, k5_10_6_6, k5_10_6_7, k5_10_6_8, k5_10_6_9, k5_10_7_0, k5_10_7_10, k5_10_7_3, k5_10_7_4, k5_10_7_5, k5_10_7_6, k5_10_7_7, k5_10_7_8, k5_10_7_9] at hC2 hC4 hC5 hC6 hC7 hC8
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 32305061359783189101379584) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 5114839281646688628382624) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3943488935520408825852) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 16565872703826958218640320) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1074560498379149568589824) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 833504674325609502375936) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 140966316217182777398951) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 35974276303448739938304) (Int.sub_nonpos_of_le hC8)
  have heq : 488192056084733216425842515865696 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 - 209887 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 heq
  omega

def Yk_q5_n11_d3_M1046140 (k : Nat) (S X3 X4 X5 X6 X7 X8 X9 X10 X11 : Int) : Int :=
  1046140 * (krawtchouk5 11 k 0 * S + krawtchouk5 11 k 3 * X3 + krawtchouk5 11 k 4 * X4 + krawtchouk5 11 k 5 * X5 + krawtchouk5 11 k 6 * X6 + krawtchouk5 11 k 7 * X7 + krawtchouk5 11 k 8 * X8 + krawtchouk5 11 k 9 * X9 + krawtchouk5 11 k 10 * X10 + krawtchouk5 11 k 11 * X11)
theorem cap_check_q5_n11_d3_M1046140_1 : 5^1 * (4 * 209887 * 209887 + 206592 * 206592) - 1046140 * 1046140 = 43428100 := by decide
theorem rho_check_q5_n11_d3_M1046140_2 : (1046140 % 390625) * (390625 - (1046140 % 390625)) = 33305944150 := by decide
theorem rho_check_q5_n11_d3_M1046140_3 : (1046140 % 25) * (25 - (1046140 % 25)) = 150 := by decide
theorem rho_check_q5_n11_d3_M1046140_4 : (1046140 % 125) * (125 - (1046140 % 125)) = 1650 := by decide
theorem rho_check_q5_n11_d3_M1046140_5 : (1046140 % 125) * (125 - (1046140 % 125)) = 1650 := by decide
theorem rho_check_q5_n11_d3_M1046140_6 : (1046140 % 3125) * (3125 - (1046140 % 3125)) = 1756650 := by decide
theorem rho_check_q5_n11_d3_M1046140_7 : (1046140 % 25) * (25 - (1046140 % 25)) = 150 := by decide
theorem rho_check_q5_n11_d3_M1046140_8 : (1046140 % 25) * (25 - (1046140 % 25)) = 150 := by decide
theorem rho_check_q5_n11_d3_M1046140_9 : (1046140 % 3125) * (3125 - (1046140 % 3125)) = 1756650 := by decide
/-- Record refutation: A_5(11, 3) <= 1046139 (Brouwer 1085053 -> 1046139, excluding M = 1046140, 9 active cuts). -/
theorem quinary_A5_11_3_M1046140_infeasible
    (S X3 X4 X5 X6 X7 X8 X9 X10 X11 : Int)
    (hS : S > 0)
    (_hX3 : X3 >= 0) (hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0)
    (hsum : X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 = 1046139 * S)
    (hC1 : Yk_q5_n11_d3_M1046140 1 S X3 X4 X5 X6 X7 X8 X9 X10 X11 <= 477709100 * S)
    (hC2 : 390625 * 1046140 * (165 * S + X3) >= 165 * (1046140 * 1046140 + 33305944150) * S)
    (hC3 : 80 * Yk_q5_n11_d3_M1046140 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 7 * Yk_q5_n11_d3_M1046140 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 1419264000 * S)
    (hC4 : 240 * Yk_q5_n11_d3_M1046140 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 80 * Yk_q5_n11_d3_M1046140 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 42 * Yk_q5_n11_d3_M1046140 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 63 * Yk_q5_n11_d3_M1046140 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 15611904000 * S)
    (hC5 : 640 * Yk_q5_n11_d3_M1046140 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 640 * Yk_q5_n11_d3_M1046140 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 56 * Yk_q5_n11_d3_M1046140 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 49 * Yk_q5_n11_d3_M1046140 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 31223808000 * S)
    (hC6 : 28672 * Yk_q5_n11_d3_M1046140 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 44800 * Yk_q5_n11_d3_M1046140 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 15360 * Yk_q5_n11_d3_M1046140 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 9600 * Yk_q5_n11_d3_M1046140 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 3640 * Yk_q5_n11_d3_M1046140 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 917 * Yk_q5_n11_d3_M1046140 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 33242001408000 * S)
    (hC7 : 10 * Yk_q5_n11_d3_M1046140 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 7 * Yk_q5_n11_d3_M1046140 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 354816000 * S)
    (hC8 : 256 * Yk_q5_n11_d3_M1046140 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 64 * Yk_q5_n11_d3_M1046140 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 495 * Yk_q5_n11_d3_M1046140 11 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 25952256000 * S)
    (hC9 : 3584 * Yk_q5_n11_d3_M1046140 3 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 2240 * Yk_q5_n11_d3_M1046140 4 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 1440 * Yk_q5_n11_d3_M1046140 5 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 600 * Yk_q5_n11_d3_M1046140 6 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 275 * Yk_q5_n11_d3_M1046140 7 S X3 X4 X5 X6 X7 X8 X9 X10 X11 + 64 * Yk_q5_n11_d3_M1046140 8 S X3 X4 X5 X6 X7 X8 X9 X10 X11 >= 2374428672000 * S)
    : False := by
  simp only [Yk_q5_n11_d3_M1046140, k5_11_11_0, k5_11_11_10, k5_11_11_11, k5_11_11_3, k5_11_11_4, k5_11_11_5, k5_11_11_6, k5_11_11_7, k5_11_11_8, k5_11_11_9, k5_11_1_0, k5_11_1_10, k5_11_1_11, k5_11_1_3, k5_11_1_4, k5_11_1_5, k5_11_1_6, k5_11_1_7, k5_11_1_8, k5_11_1_9, k5_11_3_0, k5_11_3_10, k5_11_3_11, k5_11_3_3, k5_11_3_4, k5_11_3_5, k5_11_3_6, k5_11_3_7, k5_11_3_8, k5_11_3_9, k5_11_4_0, k5_11_4_10, k5_11_4_11, k5_11_4_3, k5_11_4_4, k5_11_4_5, k5_11_4_6, k5_11_4_7, k5_11_4_8, k5_11_4_9, k5_11_5_0, k5_11_5_10, k5_11_5_11, k5_11_5_3, k5_11_5_4, k5_11_5_5, k5_11_5_6, k5_11_5_7, k5_11_5_8, k5_11_5_9, k5_11_6_0, k5_11_6_10, k5_11_6_11, k5_11_6_3, k5_11_6_4, k5_11_6_5, k5_11_6_6, k5_11_6_7, k5_11_6_8, k5_11_6_9, k5_11_7_0, k5_11_7_10, k5_11_7_11, k5_11_7_3, k5_11_7_4, k5_11_7_5, k5_11_7_6, k5_11_7_7, k5_11_7_8, k5_11_7_9, k5_11_8_0, k5_11_8_10, k5_11_8_11, k5_11_8_3, k5_11_8_4, k5_11_8_5, k5_11_8_6, k5_11_8_7, k5_11_8_8, k5_11_8_9] at hC1 hC3 hC4 hC5 hC6 hC7 hC8 hC9
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 74482646451519164920496183992320) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 6206887204293263743374681999360) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 22550752073798689346558853120) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 123535169236469723316160389120) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 15587318665119130594348400640) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1298874275451994365940572405) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1448404751902947723237459025920) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 37617498207837962081058678784) (Int.sub_nonpos_of_le hC8)
  have hm9 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1731832367269325821254096540) (Int.sub_nonpos_of_le hC9)
  have heq : 194798195318445957324446274864022118400 * (X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 - 1046139 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 heq
  omega

def Yk_q5_n8_d4_M2240 (k : Nat) (S X4 X5 X6 X7 X8 : Int) : Int :=
  2240 * (krawtchouk5 8 k 0 * S + krawtchouk5 8 k 4 * X4 + krawtchouk5 8 k 5 * X5 + krawtchouk5 8 k 6 * X6 + krawtchouk5 8 k 7 * X7 + krawtchouk5 8 k 8 * X8)
theorem rho_check_q5_n8_d4_M2240_3 : (2240 % 625) * (625 - (2240 % 625)) = 94900 := by decide
theorem rho_check_q5_n8_d4_M2240_4 : (2240 % 25) * (25 - (2240 % 25)) = 150 := by decide
theorem rho_check_q5_n8_d4_M2240_5 : (2240 % 25) * (25 - (2240 % 25)) = 150 := by decide
/-- Record refutation: A_5(8, 4) <= 2239 (Brouwer 2291 -> 2239, excluding M = 2240, 5 active cuts). -/
theorem quinary_A5_8_4_M2240_infeasible
    (S X4 X5 X6 X7 X8 : Int)
    (hS : S > 0)
    (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0) (_hX8 : X8 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 = 2239 * S)
    (hC1 : Yk_q5_n8_d4_M2240 4 S X4 X5 X6 X7 X8 >= 0)
    (hC2 : Yk_q5_n8_d4_M2240 7 S X4 X5 X6 X7 X8 >= 0)
    (hC3 : 625 * 2240 * (70 * S + X4) >= 70 * (2240 * 2240 + 94900) * S)
    (hC4 : 20 * Yk_q5_n8_d4_M2240 2 S X4 X5 X6 X7 X8 + Yk_q5_n8_d4_M2240 4 S X4 X5 X6 X7 X8 >= 168000 * S)
    (hC5 : 320 * Yk_q5_n8_d4_M2240 3 S X4 X5 X6 X7 X8 + 64 * Yk_q5_n8_d4_M2240 4 S X4 X5 X6 X7 X8 + 35 * Yk_q5_n8_d4_M2240 7 S X4 X5 X6 X7 X8 >= 43008000 * S)
    : False := by
  simp only [Yk_q5_n8_d4_M2240, k5_8_2_0, k5_8_2_4, k5_8_2_5, k5_8_2_6, k5_8_2_7, k5_8_2_8, k5_8_3_0, k5_8_3_4, k5_8_3_5, k5_8_3_6, k5_8_3_7, k5_8_3_8, k5_8_4_0, k5_8_4_4, k5_8_4_5, k5_8_4_6, k5_8_4_7, k5_8_4_8, k5_8_7_0, k5_8_7_4, k5_8_7_5, k5_8_7_6, k5_8_7_7, k5_8_7_8] at hC1 hC2 hC4 hC5
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 224) (Int.neg_nonpos_of_nonneg hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 145) (Int.neg_nonpos_of_nonneg hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 640) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 96) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 5) (Int.sub_nonpos_of_le hC5)
  have heq : 14336000 * (X4 + X5 + X6 + X7 + X8 - 2239 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) heq
  clear hm1 hm2 hm3 hm4 hm5 heq
  omega

def Yk_q5_n9_d4_M9584 (k : Nat) (S X4 X5 X6 X7 X8 X9 : Int) : Int :=
  9584 * (krawtchouk5 9 k 0 * S + krawtchouk5 9 k 4 * X4 + krawtchouk5 9 k 5 * X5 + krawtchouk5 9 k 6 * X6 + krawtchouk5 9 k 7 * X7 + krawtchouk5 9 k 8 * X8 + krawtchouk5 9 k 9 * X9)
theorem rho_check_q5_n9_d4_M9584_1 : (9584 % 3125) * (3125 - (9584 % 3125)) = 609444 := by decide
theorem rho_check_q5_n9_d4_M9584_2 : (9584 % 625) * (625 - (9584 % 625)) = 86944 := by decide
theorem rho_check_q5_n9_d4_M9584_3 : (9584 % 25) * (25 - (9584 % 25)) = 144 := by decide
theorem rho_check_q5_n9_d4_M9584_4 : (9584 % 125) * (125 - (9584 % 125)) = 3444 := by decide
theorem rho_check_q5_n9_d4_M9584_5 : (9584 % 25) * (25 - (9584 % 25)) = 144 := by decide
theorem rho_check_q5_n9_d4_M9584_6 : (9584 % 125) * (125 - (9584 % 125)) = 3444 := by decide
/-- Record refutation: A_5(9, 4) <= 9583 (Brouwer 9672 -> 9583, excluding M = 9584, 6 active cuts). -/
theorem quinary_A5_9_4_M9584_infeasible
    (S X4 X5 X6 X7 X8 X9 : Int)
    (hS : S > 0)
    (_hX4 : X4 >= 0) (_hX5 : X5 >= 0) (_hX6 : X6 >= 0) (_hX7 : X7 >= 0) (_hX8 : X8 >= 0) (_hX9 : X9 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 + X9 = 9583 * S)
    (hC1 : 3125 * 9584 * (126 * S + X4) >= 126 * (9584 * 9584 + 609444) * S)
    (hC2 : 2240 * Yk_q5_n9_d4_M9584 2 S X4 X5 X6 X7 X8 X9 + 720 * Yk_q5_n9_d4_M9584 3 S X4 X5 X6 X7 X8 X9 + 260 * Yk_q5_n9_d4_M9584 4 S X4 X5 X6 X7 X8 X9 + 51 * Yk_q5_n9_d4_M9584 5 S X4 X5 X6 X7 X8 X9 >= 2804465664 * S)
    (hC3 : 20 * Yk_q5_n9_d4_M9584 4 S X4 X5 X6 X7 X8 X9 + Yk_q5_n9_d4_M9584 5 S X4 X5 X6 X7 X8 X9 >= 4644864 * S)
    (hC4 : 240 * Yk_q5_n9_d4_M9584 3 S X4 X5 X6 X7 X8 X9 + 40 * Yk_q5_n9_d4_M9584 4 S X4 X5 X6 X7 X8 X9 + 11 * Yk_q5_n9_d4_M9584 5 S X4 X5 X6 X7 X8 X9 >= 111089664 * S)
    (hC5 : Yk_q5_n9_d4_M9584 5 S X4 X5 X6 X7 X8 X9 >= 774144 * S)
    (hC6 : 32 * Yk_q5_n9_d4_M9584 3 S X4 X5 X6 X7 X8 X9 + 8 * Yk_q5_n9_d4_M9584 5 S X4 X5 X6 X7 X8 X9 + 7 * Yk_q5_n9_d4_M9584 8 S X4 X5 X6 X7 X8 X9 >= 148119552 * S)
    : False := by
  simp only [Yk_q5_n9_d4_M9584, k5_9_2_0, k5_9_2_4, k5_9_2_5, k5_9_2_6, k5_9_2_7, k5_9_2_8, k5_9_2_9, k5_9_3_0, k5_9_3_4, k5_9_3_5, k5_9_3_6, k5_9_3_7, k5_9_3_8, k5_9_3_9, k5_9_4_0, k5_9_4_4, k5_9_4_5, k5_9_4_6, k5_9_4_7, k5_9_4_8, k5_9_4_9, k5_9_5_0, k5_9_5_4, k5_9_5_5, k5_9_5_6, k5_9_5_7, k5_9_5_8, k5_9_5_9, k5_9_8_0, k5_9_8_4, k5_9_8_5, k5_9_8_6, k5_9_8_7, k5_9_8_8, k5_9_8_9] at hC2 hC3 hC4 hC5 hC6
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1152) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 3) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 163) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 7) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 375) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 96) (Int.sub_nonpos_of_le hC6)
  have heq : 173892096 * (X4 + X5 + X6 + X7 + X8 + X9 - 9583 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 heq
  omega

def Yk_q5_n10_d4_M43562 (k : Nat) (S X4 X5 X6 X7 X8 X9 X10 : Int) : Int :=
  43562 * (krawtchouk5 10 k 0 * S + krawtchouk5 10 k 4 * X4 + krawtchouk5 10 k 5 * X5 + krawtchouk5 10 k 6 * X6 + krawtchouk5 10 k 7 * X7 + krawtchouk5 10 k 8 * X8 + krawtchouk5 10 k 9 * X9 + krawtchouk5 10 k 10 * X10)
theorem rho_check_q5_n10_d4_M43562_1 : (43562 % 15625) * (15625 - (43562 % 15625)) = 40789656 := by decide
theorem rho_check_q5_n10_d4_M43562_2 : (43562 % 3125) * (3125 - (43562 % 3125)) = 552156 := by decide
theorem rho_check_q5_n10_d4_M43562_3 : (43562 % 25) * (25 - (43562 % 25)) = 156 := by decide
theorem rho_check_q5_n10_d4_M43562_4 : (43562 % 125) * (125 - (43562 % 125)) = 3906 := by decide
theorem rho_check_q5_n10_d4_M43562_5 : (43562 % 625) * (625 - (43562 % 625)) = 82156 := by decide
theorem rho_check_q5_n10_d4_M43562_6 : (43562 % 25) * (25 - (43562 % 25)) = 156 := by decide
theorem rho_check_q5_n10_d4_M43562_7 : (43562 % 125) * (125 - (43562 % 125)) = 3906 := by decide
/-- Record refutation: A_5(10, 4) <= 43561 (Brouwer 44642 -> 43561, excluding M = 43562, 7 active cuts). -/
theorem quinary_A5_10_4_M43562_infeasible
    (S X4 X5 X6 X7 X8 X9 X10 : Int)
    (hS : S > 0)
    (_hX4 : X4 >= 0) (hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 + X9 + X10 = 43561 * S)
    (hC1 : 15625 * 43562 * (210 * S + X4) >= 210 * (43562 * 43562 + 40789656) * S)
    (hC2 : 3584 * Yk_q5_n10_d4_M43562 2 S X4 X5 X6 X7 X8 X9 X10 + 1344 * Yk_q5_n10_d4_M43562 3 S X4 X5 X6 X7 X8 X9 X10 + 624 * Yk_q5_n10_d4_M43562 4 S X4 X5 X6 X7 X8 X9 X10 + 204 * Yk_q5_n10_d4_M43562 5 S X4 X5 X6 X7 X8 X9 X10 + 41 * Yk_q5_n10_d4_M43562 6 S X4 X5 X6 X7 X8 X9 X10 >= 23747125248 * S)
    (hC3 : Yk_q5_n10_d4_M43562 5 S X4 X5 X6 X7 X8 X9 X10 >= 1677312 * S)
    (hC4 : 24 * Yk_q5_n10_d4_M43562 4 S X4 X5 X6 X7 X8 X9 X10 + 2 * Yk_q5_n10_d4_M43562 5 S X4 X5 X6 X7 X8 X9 X10 + Yk_q5_n10_d4_M43562 6 S X4 X5 X6 X7 X8 X9 X10 >= 83994624 * S)
    (hC5 : 112 * Yk_q5_n10_d4_M43562 3 S X4 X5 X6 X7 X8 X9 X10 + 24 * Yk_q5_n10_d4_M43562 4 S X4 X5 X6 X7 X8 X9 X10 + 11 * Yk_q5_n10_d4_M43562 5 S X4 X5 X6 X7 X8 X9 X10 + 2 * Yk_q5_n10_d4_M43562 6 S X4 X5 X6 X7 X8 X9 X10 >= 883341312 * S)
    (hC6 : 2 * Yk_q5_n10_d4_M43562 5 S X4 X5 X6 X7 X8 X9 X10 + 3 * Yk_q5_n10_d4_M43562 6 S X4 X5 X6 X7 X8 X9 X10 >= 20127744 * S)
    (hC7 : 128 * Yk_q5_n10_d4_M43562 4 S X4 X5 X6 X7 X8 X9 X10 + 160 * Yk_q5_n10_d4_M43562 5 S X4 X5 X6 X7 X8 X9 X10 + 63 * Yk_q5_n10_d4_M43562 9 S X4 X5 X6 X7 X8 X9 X10 >= 6719569920 * S)
    : False := by
  simp only [Yk_q5_n10_d4_M43562, k5_10_2_0, k5_10_2_10, k5_10_2_4, k5_10_2_5, k5_10_2_6, k5_10_2_7, k5_10_2_8, k5_10_2_9, k5_10_3_0, k5_10_3_10, k5_10_3_4, k5_10_3_5, k5_10_3_6, k5_10_3_7, k5_10_3_8, k5_10_3_9, k5_10_4_0, k5_10_4_10, k5_10_4_4, k5_10_4_5, k5_10_4_6, k5_10_4_7, k5_10_4_8, k5_10_4_9, k5_10_5_0, k5_10_5_10, k5_10_5_4, k5_10_5_5, k5_10_5_6, k5_10_5_7, k5_10_5_8, k5_10_5_9, k5_10_6_0, k5_10_6_10, k5_10_6_4, k5_10_6_5, k5_10_6_6, k5_10_6_7, k5_10_6_8, k5_10_6_9, k5_10_9_0, k5_10_9_10, k5_10_9_4, k5_10_9_5, k5_10_9_6, k5_10_9_7, k5_10_9_8, k5_10_9_9] at hC2 hC3 hC4 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 14001242624845056) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 39065967145215) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 11001812018666112) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 2454885939018240) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 989671167678780) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 5766490366850304) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 148161297617408) (Int.sub_nonpos_of_le hC7)
  have heq : 14231620554623476042240 * (X4 + X5 + X6 + X7 + X8 + X9 + X10 - 43561 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 heq
  omega

def Yk_q5_n11_d4_M209887 (k : Nat) (S X4 X5 X6 X7 X8 X9 X10 X11 : Int) : Int :=
  209887 * (krawtchouk5 11 k 0 * S + krawtchouk5 11 k 4 * X4 + krawtchouk5 11 k 5 * X5 + krawtchouk5 11 k 6 * X6 + krawtchouk5 11 k 7 * X7 + krawtchouk5 11 k 8 * X8 + krawtchouk5 11 k 9 * X9 + krawtchouk5 11 k 10 * X10 + krawtchouk5 11 k 11 * X11)
theorem rho_check_q5_n11_d4_M209887_1 : (209887 % 78125) * (78125 - (209887 % 78125)) = 1313462856 := by decide
theorem rho_check_q5_n11_d4_M209887_2 : (209887 % 25) * (25 - (209887 % 25)) = 156 := by decide
theorem rho_check_q5_n11_d4_M209887_3 : (209887 % 625) * (625 - (209887 % 625)) = 57856 := by decide
theorem rho_check_q5_n11_d4_M209887_4 : (209887 % 25) * (25 - (209887 % 25)) = 156 := by decide
theorem rho_check_q5_n11_d4_M209887_5 : (209887 % 625) * (625 - (209887 % 625)) = 57856 := by decide
theorem rho_check_q5_n11_d4_M209887_6 : (209887 % 125) * (125 - (209887 % 125)) = 1356 := by decide
theorem rho_check_q5_n11_d4_M209887_7 : (209887 % 25) * (25 - (209887 % 25)) = 156 := by decide
theorem rho_check_q5_n11_d4_M209887_8 : (209887 % 15625) * (15625 - (209887 % 15625)) = 59931606 := by decide
/-- Record refutation: A_5(11, 4) <= 209886 (Brouwer 217013 -> 209886, excluding M = 209887, 8 active cuts). -/
theorem quinary_A5_11_4_M209887_infeasible
    (S X4 X5 X6 X7 X8 X9 X10 X11 : Int)
    (hS : S > 0)
    (hX4 : X4 >= 0) (_hX5 : X5 >= 0) (hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0)
    (hsum : X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 = 209886 * S)
    (hC1 : 78125 * 209887 * (330 * S + X4) >= 330 * (209887 * 209887 + 1313462856) * S)
    (hC2 : 10 * Yk_q5_n11_d4_M209887 6 S X4 X5 X6 X7 X8 X9 X10 X11 + 7 * Yk_q5_n11_d4_M209887 7 S X4 X5 X6 X7 X8 X9 X10 X11 >= 369008640 * S)
    (hC3 : 896 * Yk_q5_n11_d4_M209887 3 S X4 X5 X6 X7 X8 X9 X10 X11 + 1512 * Yk_q5_n11_d4_M209887 4 S X4 X5 X6 X7 X8 X9 X10 X11 + 330 * Yk_q5_n11_d4_M209887 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 155 * Yk_q5_n11_d4_M209887 6 S X4 X5 X6 X7 X8 X9 X10 X11 + 28 * Yk_q5_n11_d4_M209887 7 S X4 X5 X6 X7 X8 X9 X10 X11 >= 68427448320 * S)
    (hC4 : 4 * Yk_q5_n11_d4_M209887 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 5 * Yk_q5_n11_d4_M209887 6 S X4 X5 X6 X7 X8 X9 X10 X11 >= 73801728 * S)
    (hC5 : 5376 * Yk_q5_n11_d4_M209887 3 S X4 X5 X6 X7 X8 X9 X10 X11 + 1232 * Yk_q5_n11_d4_M209887 4 S X4 X5 X6 X7 X8 X9 X10 X11 + 1140 * Yk_q5_n11_d4_M209887 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 230 * Yk_q5_n11_d4_M209887 6 S X4 X5 X6 X7 X8 X9 X10 X11 + 63 * Yk_q5_n11_d4_M209887 7 S X4 X5 X6 X7 X8 X9 X10 X11 >= 136854896640 * S)
    (hC6 : 64 * Yk_q5_n11_d4_M209887 5 S X4 X5 X6 X7 X8 X9 X10 X11 + 9 * Yk_q5_n11_d4_M209887 10 S X4 X5 X6 X7 X8 X9 X10 X11 >= 1466302464 * S)
    (hC7 : 640 * Yk_q5_n11_d4_M209887 6 S X4 X5 X6 X7 X8 X9 X10 X11 + 448 * Yk_q5_n11_d4_M209887 7 S X4 X5 X6 X7 X8 X9 X10 X11 + 315 * Yk_q5_n11_d4_M209887 10 S X4 X5 X6 X7 X8 X9 X10 X11 >= 47233105920 * S)
    (hC8 : 15625 * 209887 * (1351680 * S + 4096 * X4 + X7 + 8 * X8 + 36 * X9 + 120 * X10 + 330 * X11) >= 1351680 * (209887 * 209887 + 59931606) * S)
    : False := by
  simp only [Yk_q5_n11_d4_M209887, k5_11_10_0, k5_11_10_10, k5_11_10_11, k5_11_10_4, k5_11_10_5, k5_11_10_6, k5_11_10_7, k5_11_10_8, k5_11_10_9, k5_11_3_0, k5_11_3_10, k5_11_3_11, k5_11_3_4, k5_11_3_5, k5_11_3_6, k5_11_3_7, k5_11_3_8, k5_11_3_9, k5_11_4_0, k5_11_4_10, k5_11_4_11, k5_11_4_4, k5_11_4_5, k5_11_4_6, k5_11_4_7, k5_11_4_8, k5_11_4_9, k5_11_5_0, k5_11_5_10, k5_11_5_11, k5_11_5_4, k5_11_5_5, k5_11_5_6, k5_11_5_7, k5_11_5_8, k5_11_5_9, k5_11_6_0, k5_11_6_10, k5_11_6_11, k5_11_6_4, k5_11_6_5, k5_11_6_6, k5_11_6_7, k5_11_6_8, k5_11_6_9, k5_11_7_0, k5_11_7_10, k5_11_7_11, k5_11_7_4, k5_11_7_5, k5_11_7_6, k5_11_7_7, k5_11_7_8, k5_11_7_9] at hC2 hC3 hC4 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 179105492729856) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 38920194561424) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1489392674616) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 68883295718160) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 199448330004) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 13863332159523) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 30346444800) (Int.sub_nonpos_of_le hC7)
  have hm8 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 21863463468) (Int.sub_nonpos_of_le hC8)
  have heq : 7443199083201244758016 * (X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 - 209886 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 heq
  omega

def Yk_q5_n11_d5_M43562 (k : Nat) (S X5 X6 X7 X8 X9 X10 X11 : Int) : Int :=
  43562 * (krawtchouk5 11 k 0 * S + krawtchouk5 11 k 5 * X5 + krawtchouk5 11 k 6 * X6 + krawtchouk5 11 k 7 * X7 + krawtchouk5 11 k 8 * X8 + krawtchouk5 11 k 9 * X9 + krawtchouk5 11 k 10 * X10 + krawtchouk5 11 k 11 * X11)
theorem rho_check_q5_n11_d5_M43562_1 : (43562 % 15625) * (15625 - (43562 % 15625)) = 40789656 := by decide
theorem rho_check_q5_n11_d5_M43562_2 : (43562 % 3125) * (3125 - (43562 % 3125)) = 552156 := by decide
theorem rho_check_q5_n11_d5_M43562_3 : (43562 % 25) * (25 - (43562 % 25)) = 156 := by decide
theorem rho_check_q5_n11_d5_M43562_4 : (43562 % 125) * (125 - (43562 % 125)) = 3906 := by decide
theorem rho_check_q5_n11_d5_M43562_5 : (43562 % 625) * (625 - (43562 % 625)) = 82156 := by decide
theorem rho_check_q5_n11_d5_M43562_6 : (43562 % 125) * (125 - (43562 % 125)) = 3906 := by decide
theorem rho_check_q5_n11_d5_M43562_7 : (43562 % 25) * (25 - (43562 % 25)) = 156 := by decide
/-- Record refutation: A_5(11, 5) <= 43561 (Brouwer 44379 -> 43561, excluding M = 43562, 7 active cuts). -/
theorem quinary_A5_11_5_M43562_infeasible
    (S X5 X6 X7 X8 X9 X10 X11 : Int)
    (hS : S > 0)
    (hX5 : X5 >= 0) (_hX6 : X6 >= 0) (hX7 : X7 >= 0) (hX8 : X8 >= 0) (hX9 : X9 >= 0) (hX10 : X10 >= 0) (hX11 : X11 >= 0)
    (hsum : X5 + X6 + X7 + X8 + X9 + X10 + X11 = 43561 * S)
    (hC1 : 15625 * 43562 * (462 * S + X5) >= 462 * (43562 * 43562 + 40789656) * S)
    (hC2 : 32256 * Yk_q5_n11_d5_M43562 2 S X5 X6 X7 X8 X9 X10 X11 + 10752 * Yk_q5_n11_d5_M43562 3 S X5 X6 X7 X8 X9 X10 X11 + 4368 * Yk_q5_n11_d5_M43562 4 S X5 X6 X7 X8 X9 X10 X11 + 1224 * Yk_q5_n11_d5_M43562 5 S X5 X6 X7 X8 X9 X10 X11 + 205 * Yk_q5_n11_d5_M43562 6 S X5 X6 X7 X8 X9 X10 X11 >= 261218377728 * S)
    (hC3 : Yk_q5_n11_d5_M43562 5 S X5 X6 X7 X8 X9 X10 X11 >= 3075072 * S)
    (hC4 : 168 * Yk_q5_n11_d5_M43562 4 S X5 X6 X7 X8 X9 X10 X11 + 12 * Yk_q5_n11_d5_M43562 5 S X5 X6 X7 X8 X9 X10 X11 + 5 * Yk_q5_n11_d5_M43562 6 S X5 X6 X7 X8 X9 X10 X11 >= 923940864 * S)
    (hC5 : 448 * Yk_q5_n11_d5_M43562 3 S X5 X6 X7 X8 X9 X10 X11 + 84 * Yk_q5_n11_d5_M43562 4 S X5 X6 X7 X8 X9 X10 X11 + 33 * Yk_q5_n11_d5_M43562 5 S X5 X6 X7 X8 X9 X10 X11 + 5 * Yk_q5_n11_d5_M43562 6 S X5 X6 X7 X8 X9 X10 X11 >= 4858377216 * S)
    (hC6 : 448 * Yk_q5_n11_d5_M43562 4 S X5 X6 X7 X8 X9 X10 X11 + 480 * Yk_q5_n11_d5_M43562 5 S X5 X6 X7 X8 X9 X10 X11 + 63 * Yk_q5_n11_d5_M43562 9 S X5 X6 X7 X8 X9 X10 X11 >= 36957634560 * S)
    (hC7 : 4 * Yk_q5_n11_d5_M43562 5 S X5 X6 X7 X8 X9 X10 X11 + 5 * Yk_q5_n11_d5_M43562 6 S X5 X6 X7 X8 X9 X10 X11 >= 73801728 * S)
    : False := by
  simp only [Yk_q5_n11_d5_M43562, k5_11_2_0, k5_11_2_10, k5_11_2_11, k5_11_2_5, k5_11_2_6, k5_11_2_7, k5_11_2_8, k5_11_2_9, k5_11_3_0, k5_11_3_10, k5_11_3_11, k5_11_3_5, k5_11_3_6, k5_11_3_7, k5_11_3_8, k5_11_3_9, k5_11_4_0, k5_11_4_10, k5_11_4_11, k5_11_4_5, k5_11_4_6, k5_11_4_7, k5_11_4_8, k5_11_4_9, k5_11_5_0, k5_11_5_10, k5_11_5_11, k5_11_5_5, k5_11_5_6, k5_11_5_7, k5_11_5_8, k5_11_5_9, k5_11_6_0, k5_11_6_10, k5_11_6_11, k5_11_6_5, k5_11_6_6, k5_11_6_7, k5_11_6_8, k5_11_6_9, k5_11_9_0, k5_11_9_10, k5_11_9_11, k5_11_9_5, k5_11_9_6, k5_11_9_7, k5_11_9_8, k5_11_9_9] at hC2 hC3 hC4 hC5 hC6 hC7
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 351545042822400) (Int.sub_nonpos_of_le hC1)
  have hm2 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 196174689075) (Int.sub_nonpos_of_le hC2)
  have hm3 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 331481920946400) (Int.sub_nonpos_of_le hC3)
  have hm4 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 12327519859200) (Int.sub_nonpos_of_le hC4)
  have hm5 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 9939517579800) (Int.sub_nonpos_of_le hC5)
  have hm6 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 1488021345280) (Int.sub_nonpos_of_le hC6)
  have hm7 := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= 86871491509824) (Int.sub_nonpos_of_le hC7)
  have heq : 786127518698296284806 * (X5 + X6 + X7 + X8 + X9 + X10 + X11 - 43561 * S) <= 0 := by
    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  clear hC1 hC2 hC3 hC4 hC5 hC6 hC7 hsum
  have hcomb := Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (Int.add_nonpos (hm1) hm2) hm3) hm4) hm5) hm6) hm7) heq
  clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 heq
  omega

/-! ## Part VI: Axiom Audit (`#print axioms`) -/

#print axioms eisenstein_norm_eq
#print axioms eisenstein_norm_nonneg
#print axioms eisenstein_norm_mod3_and_ge_one
#print axioms eisenstein_mod3_zero_not_div9
#print axioms parity_norm_odd_ge_one
#print axioms cyc5_norm_mod5_eq
#print axioms cyc5_galois_amgm_eq
#print axioms cyc5_orbit_sum_eq_sos
#print axioms cyc5_orbit_sum_ge_rho5
#print axioms cyc5_galois_orbit_ge_four
#print axioms cyc5_pointwise_lt_one_orbit_ge_four
#print axioms ternary_A3_9_3_M921_infeasible
#print axioms ternary_A3_10_3_M2747_infeasible
#print axioms ternary_A3_11_3_M6989_infeasible
#print axioms ternary_A3_14_3_M153420_infeasible
#print axioms ternary_A3_15_3_M434677_infeasible
#print axioms ternary_A3_10_4_M888_infeasible
#print axioms ternary_A3_12_5_M1547_infeasible
#print axioms ternary_A3_16_5_M77195_infeasible
#print axioms quaternary_A4_6_3_M172_infeasible
#print axioms quaternary_A4_7_3_M585_infeasible
#print axioms quaternary_A4_8_3_M2250_infeasible
#print axioms quaternary_A4_9_3_M8984_infeasible
#print axioms quaternary_A4_10_3_M30247_infeasible
#print axioms quaternary_A4_11_3_M108468_infeasible
#print axioms quaternary_A4_12_3_M416455_infeasible
#print axioms quaternary_A4_8_4_M585_infeasible
#print axioms quaternary_A4_9_4_M2250_infeasible
#print axioms quaternary_A4_11_4_M30248_infeasible
#print axioms quaternary_A4_12_4_M108506_infeasible
#print axioms quaternary_A4_11_5_M6214_infeasible
#print axioms quaternary_A4_12_5_M20767_infeasible
#print axioms quinary_A5_7_3_M2240_infeasible
#print axioms quinary_A5_8_3_M9588_infeasible
#print axioms quinary_A5_9_3_M43576_infeasible
#print axioms quinary_A5_10_3_M209888_infeasible
#print axioms quinary_A5_11_3_M1046140_infeasible
#print axioms quinary_A5_8_4_M2240_infeasible
#print axioms quinary_A5_9_4_M9584_infeasible
#print axioms quinary_A5_10_4_M43562_infeasible
#print axioms quinary_A5_11_4_M209887_infeasible
#print axioms quinary_A5_11_5_M43562_infeasible

end QaryFarkasMaster
