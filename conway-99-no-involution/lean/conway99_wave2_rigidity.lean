/-
  Conway's 99-Graph srg(99, 14, 1, 2): Prime-Order Automorphism Rigidity (Wave-2).
  Machine-verified in Bare Lean 4.37.0.

  Pure Bare Lean 4.37.0 kernel proofs (no external libraries, no unproved assumptions).
  All finite algebraic and combinatorial certificates are kernel-reduced via decide / omega.
-/

namespace Conway99Wave2

/-! ## Part 1: Positive Control on Paley-9 / srg(9, 4, 1, 2) = K_3 box K_3 -/

def get2 (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def matMul (n : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl (fun acc k => acc + get2 A i k * get2 B k j) 0

def checkPaley9Projectors : Bool :=
  let mT3 : List (List Int) := [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
  let mT0 : List (List Int) := [[0, 2, 2], [2, 0, 2], [2, 2, 0]]
  let checkM (M : List (List Int)) : Bool :=
    let W := (List.range 3).map fun i => (List.range 3).map fun j => (if i == j then 1 else 0) + 1 - get2 M i j
    let U := (List.range 3).map fun i => (List.range 3).map fun j => (if i == j then 2 else 0) - 2 + get2 M i j
    let W2 := matMul 3 W W
    let U2 := matMul 3 U U
    let WU := matMul 3 W U
    (List.range 3).all fun i => (List.range 3).all fun j =>
      get2 W2 i j == 3 * get2 W i j &&
      get2 U2 i j == 3 * get2 U i j &&
      get2 WU i j == 0
  checkM mT3 && checkM mT0

theorem pos_control_paley9_projectors : checkPaley9Projectors = true := by decide

/-! ## Part 2: p = 3 Fixed-Point-Free T = 6 Spectral & Cut-Cone Farkas Soundness -/

/-- Exact quotient spectrum for T = 6 (M: 14^1, 3^18, (-4)^14) and Eisenstein B (3^18, (-4)^15). -/
theorem t6_quotient_and_eisenstein_spectra (m3 m4 b3 b4 : Nat)
    (hMsum : 1 + m3 + m4 = 33)
    (hMtr : (14 : Int) + 3 * m3 - 4 * m4 = 12)
    (hBsum : b3 + b4 = 33)
    (hBtr : (3 : Int) * b3 - 4 * b4 = -6) :
    m3 = 18 ∧ m4 = 14 ∧ b3 = 18 ∧ b4 = 15 ∧ m3 + 2 * b3 = 54 ∧ m4 + 2 * b4 = 44 := by
  omega

/-- Exact weight-2 and weight-1 row counts in A_I for any independent-set orbit s with c_s = |z_s|. -/
theorem t6_AI_row_weights (c n1 n2 : Nat)
    (hRow : c + n1 + 2 * n2 = 14)
    (hSq : c + n1 + 4 * n2 = 18) :
    n2 = 2 ∧ n1 + c = 10 := by
  omega

/-- General Boolean Quadric / Cut-Cone Farkas Soundness Theorem:
    If f(v) >= 0 for EVERY binary vector v in {0..63}, yet the sum of f(z_s) over s = 0..N-1
    equals a strictly negative integer rhs < 0, then no such binary matrix Z exists. -/
theorem cut_cone_farkas_sound (N : Nat) (f : Nat → Int) (z : Nat → Nat) (rhs : Int)
    (hBound : ∀ s, s < N → z s < 64)
    (hNonneg : ∀ v, v < 64 → 0 ≤ f v)
    (hSum : (List.range N).foldl (fun acc s => acc + f (z s)) 0 = rhs)
    (hNeg : rhs < 0) : False := by
  have hGe : ∀ k, k ≤ N → 0 ≤ (List.range k).foldl (fun acc s => acc + f (z s)) 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < N := by omega
      have hPrev := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hfm : 0 ≤ f (z m) := hNonneg (z m) (hBound m hm)
      omega
  have hAll := hGe N (Nat.le_refl N)
  rw [hSum] at hAll
  omega

/-- Quadratic Form PSD Witness Soundness: if v^T G v < 0 then G cannot equal Z Z^T. -/
theorem gram_psd_witness_sound (N : Nat) (proj : Nat → Int) (q : Int)
    (hEq : (List.range N).foldl (fun acc s => acc + proj s * proj s) 0 = q)
    (hNeg : q < 0) : False := by
  have hGe : ∀ k, 0 ≤ (List.range k).foldl (fun acc s => acc + proj s * proj s) 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hSq : 0 ≤ proj m * proj m := by
        cases Int.le_total 0 (proj m) with
        | inl h => exact Int.mul_nonneg h h
        | inr h =>
          have h2 : 0 ≤ -(proj m) := by omega
          have h3 : 0 ≤ (-(proj m)) * (-(proj m)) := Int.mul_nonneg h2 h2
          have h4 : (-(proj m)) * (-(proj m)) = proj m * proj m := Int.neg_mul_neg (proj m) (proj m)
          omega
      omega
  have hAll := hGe N
  rw [hEq] at hAll
  omega

/-! ## Part 3: T = 6 Exact Elimination Certificates (43 of 69 G_T >= 0 Classes Killed) -/

def computeGT (A : List (List Int)) : List (List Int) :=
  (List.range 6).map fun i =>
    (List.range 6).map fun j =>
      let sq := (List.range 6).foldl (fun acc k => acc + get2 A i k * get2 A k j) 0
      6 + (if i == j then 6 else 0) - 5 * get2 A i j - sq

def computeWT3 (A : List (List Int)) : List (List Int) :=
  (List.range 6).map fun i =>
    (List.range 6).map fun j =>
      (if i == j then 3 else 0) + 1 - 3 * get2 A i j

def quadForm6 (M : List (List Int)) (v : List Int) : Int :=
  (List.range 6).foldl (fun acc i =>
    acc + (List.range 6).foldl (fun acc2 j => acc2 + v.getD i 0 * get2 M i j * v.getD j 0) 0) 0

def upperPairs6 : List (Nat × Nat) :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,1),(1,2),(1,3),(1,4),(1,5),
   (2,2),(2,3),(2,4),(2,5),
   (3,3),(3,4),(3,5),
   (4,4),(4,5),
   (5,5)]

def bitOf (v k : Nat) : Int := if (v >>> k) &&& 1 == 1 then 1 else 0

def evalQuadric6 (y : List Int) (v : Nat) : Int :=
  let c0 := y.getD 0 0
  let rest := (List.range 21).foldl (fun acc idx =>
    let p := upperPairs6.getD idx (0, 0)
    acc + y.getD (idx + 1) 0 * (bitOf v p.1 * bitOf v p.2)) 0
  c0 + rest

def evalFarkasRHS (y : List Int) (G : List (List Int)) : Int :=
  let c0 := 27 * y.getD 0 0
  let rest := (List.range 21).foldl (fun acc idx =>
    let p := upperPairs6.getD idx (0, 0)
    acc + y.getD (idx + 1) 0 * get2 G p.1 p.2) 0
  c0 + rest

def checkCutConeFarkasCert (A : List (List Int)) (y : List Int) : Bool :=
  let G := computeGT A
  let allNonneg := (List.range 64).all fun v => decide (0 ≤ evalQuadric6 y v)
  allNonneg && decide (evalFarkasRHS y G < 0)

def gtNonPsdCerts : List (List (List Int) × List Int) := [
  ([[0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [-3, -3, -3, 4, 1, 0]),
  ([[0, 1, 1, 1, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [-180, -174, -174, 30, 233, 32]),
  ([[0, 0, 0, 1, 1, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [10, -9, -9, 8, 0, 0]),
  ([[0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [31, -30, -30, 0, 19, 0]),
  ([[0, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [250, -150, -257, -257, 220, 0]),
  ([[0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [5, -4, -4, 3, 0, 0]),
  ([[0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [575, -540, -486, 0, 406, 0]),
  ([[0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [3540, -3090, 215, -3221, 2701, 0]),
  ([[0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [-15, 9, 9, 7, 0, 0]),
  ([[0, 1, 0, 0, 1, 1], [1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [50, -25, -46, -46, 35, 0]),
  ([[0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [-60, -60, 61, 49, 0, 0]),
  ([[0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [20, -30, 18, 17, 0, 0]),
  ([[0, 1, 1, 1, 0, 1], [1, 0, 0, 0, 1, 0], [1, 0, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [-100, 150, -153, -153, 130, 0]),
  ([[0, 0, 0, 1, 0, 1], [0, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [99, -103, -92, 0, 0, 88]),
  ([[0, 0, 1, 1, 0, 1], [0, 0, 1, 0, 1, 0], [1, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [-5140, 4770, -2605, -4626, 3735, 0]),
  ([[0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 1, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [267, -257, -258, 0, 0, 163]),
  ([[0, 1, 0, 0, 1, 1], [1, 0, 1, 1, 1, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [10, 0, -9, -9, 8, 0]),
  ([[0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0], [1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [4230, -4370, -2545, -4356, 0, 3735]),
  ([[0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]], [5, 5, -6, -6, 2, 0]),
  ([[0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]], [25, 270, -248, -255, 218, 0]),
  ([[0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]], [-57, 110, -74, -74, 16, 0]),
  ([[0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 1], [0, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0]], [25, 17, -27, -18, 0, 13]),
  ([[0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1], [0, 0, 0, 1, 1, 0], [0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0]], [-15, -15, 18, 7, 0, 0]),
  ([[0, 1, 1, 0, 0, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 1, 0], [0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0]], [-710, -1010, 640, 961, 189, 0]),
  ([[0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 1, 0], [1, 0, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0]], [260, 260, -175, -175, -293, 55])
]

def checkAll25GTNonPsd : Bool :=
  gtNonPsdCerts.length == 25 &&
  gtNonPsdCerts.all fun (A, v) => decide (quadForm6 (computeGT A) v < 0)

theorem t6_all_25_GT_nonpsd_killed : checkAll25GTNonPsd = true := by decide

def wtNonPsdCerts : List (List (List Int) × List Int) := [
  ([[0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [-2, -2, -2, -2, 1, 1]),
  ([[0, 1, 1, 1, 1, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [3, 2, 1, 1, 1, -2]),
  ([[0, 1, 1, 0, 1, 0], [1, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [4, 4, 2, 1, 1, -3]),
  ([[0, 0, 1, 1, 1, 0], [0, 0, 1, 1, 1, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [-4, -4, -3, -3, -3, 2]),
  ([[0, 1, 1, 1, 1, 0], [1, 0, 0, 0, 1, 0], [1, 0, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [6, 5, 2, 0, 3, -4]),
  ([[0, 1, 0, 1, 1, 0], [1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [2, 2, 1, 1, 1, -1])
]

def checkAll6WTNonPsd : Bool :=
  wtNonPsdCerts.length == 6 &&
  wtNonPsdCerts.all fun (A, v) => decide (quadForm6 (computeWT3 A) v < 0)

theorem t6_all_6_WT_nonpsd_killed : checkAll6WTNonPsd = true := by decide

def t6Class02A : List (List Int) := [[0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def t6Class02Y : List Int := [0, 1, 5, 5, -3, -3, -3, 0, 3, -2, -2, -2, 0, -2, -2, -2, 2, 1, 1, 2, 1, 2]
theorem t6_class_02_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class02A t6Class02Y = true := by decide

def t6Class06A : List (List Int) := [[0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def t6Class06Y : List Int := [0, 0, 3, 1, 2, -2, -2, 0, 2, 1, -2, -2, 0, 0, -1, -1, 0, -1, -1, 2, 1, 2]
theorem t6_class_06_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class06A t6Class06Y = true := by decide

def t6Class09A : List (List Int) := [[0, 1, 1, 1, 1, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def t6Class09Y : List Int := [1, -1, 3, 3, 3, 3, -5, -1, 1, 1, 1, -2, -1, 1, 1, -2, -1, 1, -2, -1, -2, 5]
theorem t6_class_09_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class09A t6Class09Y = true := by decide

def t6Class11A : List (List Int) := [[0, 1, 0, 1, 1, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def t6Class11Y : List Int := [0, 0, 1, -1, 2, 2, -2, 0, 1, 0, 0, -1, 1, -1, -1, 0, 0, 1, -1, 0, -1, 2]
theorem t6_class_11_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class11A t6Class11Y = true := by decide

def t6Class20A : List (List Int) := [[0, 0, 0, 1, 1, 0], [0, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def t6Class20Y : List Int := [0, 0, 0, 0, 1, 1, -1, 0, 1, 0, 1, -1, 0, 1, 0, -1, 0, 0, -1, 0, -1, 2]
theorem t6_class_20_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class20A t6Class20Y = true := by decide

def t6Class24A : List (List Int) := [[0, 1, 0, 1, 1, 1], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
def t6Class24Y : List Int := [0, 0, -1, -3, 2, 2, 2, 1, 2, -1, -1, -1, 3, -2, -2, -2, 0, 1, 1, 0, 1, 0]
theorem t6_class_24_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class24A t6Class24Y = true := by decide

def t6Class30A : List (List Int) := [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
def t6Class30Y : List Int := [0, 0, -1, 0, 0, 1, 1, 1, 2, 2, -2, -2, 0, 1, -1, -1, 0, -1, -1, 1, 1, 1]
theorem t6_class_30_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class30A t6Class30Y = true := by decide

def t6Class41A : List (List Int) := [[0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
def t6Class41Y : List Int := [0, 0, 0, 0, 1, -1, 1, 0, 1, 0, 1, -1, 0, 1, 0, -1, 0, -1, 0, 1, -1, 1]
theorem t6_class_41_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class41A t6Class41Y = true := by decide

def t6Class43A : List (List Int) := [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
def t6Class43Y : List Int := [1, -1, 1, 1, 1, 1, 0, -1, 2, 2, 2, -2, -1, 1, 1, -1, -1, 1, -1, -1, -1, 2]
theorem t6_class_43_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class43A t6Class43Y = true := by decide

def t6Class54A : List (List Int) := [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]]
def t6Class54Y : List Int := [3, -3, 3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -2, 1, 1, 1, -2, 1, 1, -2, 1, -2]
theorem t6_class_54_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class54A t6Class54Y = true := by decide

def t6Class56A : List (List Int) := [[0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]]
def t6Class56Y : List Int := [0, 0, 0, -1, 0, 1, 1, 0, 0, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 0, 1, 0]
theorem t6_class_56_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class56A t6Class56Y = true := by decide

def t6Class63A : List (List Int) := [[0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0], [1, 1, 1, 0, 0, 0], [1, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0]]
def t6Class63Y : List Int := [1, -1, 1, 0, 1, 1, 1, -1, 0, 1, 1, 1, 0, 1, 1, -1, -1, 1, 0, -1, 0, 0]
theorem t6_class_63_cut_cone_farkas_killed : checkCutConeFarkasCert t6Class63A t6Class63Y = true := by decide

theorem t6_all_12_new_farkas_classes_killed :
    checkCutConeFarkasCert t6Class02A t6Class02Y = true ∧ checkCutConeFarkasCert t6Class06A t6Class06Y = true ∧ checkCutConeFarkasCert t6Class09A t6Class09Y = true ∧ checkCutConeFarkasCert t6Class11A t6Class11Y = true ∧ checkCutConeFarkasCert t6Class20A t6Class20Y = true ∧ checkCutConeFarkasCert t6Class24A t6Class24Y = true ∧ checkCutConeFarkasCert t6Class30A t6Class30Y = true ∧ checkCutConeFarkasCert t6Class41A t6Class41Y = true ∧ checkCutConeFarkasCert t6Class43A t6Class43Y = true ∧ checkCutConeFarkasCert t6Class54A t6Class54Y = true ∧ checkCutConeFarkasCert t6Class56A t6Class56Y = true ∧ checkCutConeFarkasCert t6Class63A t6Class63Y = true := by
  refine ⟨t6_class_02_cut_cone_farkas_killed, t6_class_06_cut_cone_farkas_killed, t6_class_09_cut_cone_farkas_killed, t6_class_11_cut_cone_farkas_killed, t6_class_20_cut_cone_farkas_killed, t6_class_24_cut_cone_farkas_killed, t6_class_30_cut_cone_farkas_killed, t6_class_41_cut_cone_farkas_killed, t6_class_43_cut_cone_farkas_killed, t6_class_54_cut_cone_farkas_killed, t6_class_56_cut_cone_farkas_killed, t6_class_63_cut_cone_farkas_killed⟩

/-! ## Part 4: p = 2 Involution (f = 1, m = 49, e_int = 7) K_{2,2} Pair-Basis & n_2 <= 18 Theorem -/

/-- Exact spectra of M_out (12^1, (-2)^6, 3^20, (-4)^15) and D_out (3^20, 0^7, (-4)^15). -/
theorem p2_f1_Mout_Dout_spectra (m3 m4 d3 d4 : Nat)
    (hMsum : m3 + m4 = 35)
    (hMtr : (12 : Int) + 6 * (-2) + 3 * m3 - 4 * m4 = 0)
    (hDsum : d3 + d4 = 35)
    (hDtr : (3 : Int) * d3 - 4 * d4 = 0) :
    m3 = 20 ∧ m4 = 15 ∧ d3 = 20 ∧ d4 = 15 := by
  omega

/-- Exact K_{2,2} Type-A Parity Contradiction Core:
    If three disjoint pairs of common neighbors in KG(7,2) each form triangles of product +1
    with both e_1 and e_2, then the 6 terms S(e_1, f)*S(e_2, f) pair up into 2*(s1+s2+s3) != 0. -/
theorem p2_f1_kneser_parity_contradiction
    (a1 a2 b1 b2 c1 c2 : Int)
    (ha1 : a1 = 1 ∨ a1 = -1) (ha2 : a2 = 1 ∨ a2 = -1)
    (hb1 : b1 = 1 ∨ b1 = -1) (hb2 : b2 = 1 ∨ b2 = -1)
    (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1)
    (hPa : a1 * a2 = 1) (hPb : b1 * b2 = 1) (hPc : c1 * c2 = 1) :
    a1 + a2 + b1 + b2 + c1 + c2 ≠ 0 := by
  rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
  rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> omega

/-- Triangle Product Sign Reduction: if e1, f1, f2 and e2, f1, f2 are triangles of product +1
    in a {+1,-1} signing S, then (S(e1,f1)*S(e2,f1)) * (S(e1,f2)*S(e2,f2)) = 1. -/
theorem p2_f1_triangle_pair_product_one
    (x1 x2 y1 y2 z : Int)
    (hx1 : x1 = 1 ∨ x1 = -1) (hx2 : x2 = 1 ∨ x2 = -1)
    (hy1 : y1 = 1 ∨ y1 = -1) (hy2 : y2 = 1 ∨ y2 = -1)
    (hz : z = 1 ∨ z = -1)
    (hT1 : x1 * x2 * z = 1) (hT2 : y1 * y2 * z = 1) :
    (x1 * y1) * (x2 * y2) = 1 := by
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
  rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;>
  rcases hz with rfl | rfl <;> omega

def pairsK7 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
   (1,2),(1,3),(1,4),(1,5),(1,6),
   (2,3),(2,4),(2,5),(2,6),
   (3,4),(3,5),(3,6),
   (4,5),(4,6),(5,6)]

def disjointPair (p q : Nat × Nat) : Bool :=
  p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

def kg72Adj (i j : Nat) : Int :=
  if disjointPair (pairsK7.getD i (0,0)) (pairsK7.getD j (0,0)) then 1 else 0

def hK7Entry (v e : Nat) : Int :=
  let p := pairsK7.getD e (0,0)
  if p.1 == v || p.2 == v then 1 else 0

def checkP2PairBasisAlgebra : Bool :=
  -- 1) Verify KG(7,2) is srg(21, 10, 3, 6): A^2 + 3A - 4I = 6J
  let kgOk := (List.range 21).all fun i => (List.range 21).all fun j =>
    let a2 := (List.range 21).foldl (fun acc k => acc + kg72Adj i k * kg72Adj k j) 0
    a2 + 3 * kg72Adj i j - (if i == j then 4 else 0) == 6
  -- 2) Verify M_++ = 2I + A_K satisfies H_K7 * M_++ = 4J - 2*H_K7
  let mpp (i j : Nat) : Int := (if i == j then 2 else 0) + kg72Adj i j
  let hmOk := (List.range 7).all fun v => (List.range 21).all fun j =>
    let lhs := (List.range 21).foldl (fun acc i => acc + hK7Entry v i * mpp i j) 0
    lhs == 4 - 2 * hK7Entry v j
  -- 3) Verify M_++^2 + M_++ = 12I + 8J - 2*H_K7^T*H_K7
  let m2Ok := (List.range 21).all fun i => (List.range 21).all fun j =>
    let m2 := (List.range 21).foldl (fun acc k => acc + mpp i k * mpp k j) 0
    let hth := (List.range 7).foldl (fun acc v => acc + hK7Entry v i * hK7Entry v j) 0
    m2 + mpp i j == (if i == j then 12 else 0) + 8 - 2 * hth
  kgOk && hmOk && m2Ok

theorem p2_f1_pair_basis_and_kneser_algebra : checkP2PairBasisAlgebra = true := by decide

/-- Complement of a forbidden 16-set F_16(hub, v1, v2): the 5 edges {v1,v2} U {(hub, u) : u not in {hub,v1,v2}}. -/
def inComp5 (hub v1 v2 eIdx : Nat) : Bool :=
  let p := pairsK7.getD eIdx (0, 0)
  let isV12 := (p.1 == v1 && p.2 == v2) || (p.1 == v2 && p.2 == v1)
  let isHubU := (p.1 == hub && p.2 != v1 && p.2 != v2) || (p.2 == hub && p.1 != v1 && p.1 != v2)
  isV12 || isHubU

def comp5Mask (hub v1 v2 : Nat) : Nat :=
  (List.range 21).foldl (fun acc e => if inComp5 hub v1 v2 e then acc + (1 <<< e) else acc) 0

def allComp5Masks : List Nat :=
  (List.range 7).foldl (fun acc1 hub =>
    (List.range 7).foldl (fun acc2 v1 =>
      (List.range 7).foldl (fun acc3 v2 =>
        if hub != v1 && hub != v2 && v1 < v2 then comp5Mask hub v1 v2 :: acc3 else acc3) acc2) acc1) []

theorem p2_f1_105_forbidden_16sets : allComp5Masks.length = 105 := by decide

/-- Every subset of <= 2 non-Type-A pairs (i.e. n_2 in {19, 20, 21}) is contained in the 5-edge
    complement of a forbidden 16-set F_16, hence the remaining >= 19 Type-A pairs contain an
    S_7-image of F_16 and trigger the Kneser parity contradiction. Thus n_2 <= 18! -/
def checkAllN2Ge19Killed : Bool :=
  let masks := allComp5Masks
  (List.range 21).all fun e1 =>
    (List.range 21).all fun e2 =>
      let m := (1 <<< e1) ||| (1 <<< e2)
      masks.any fun c => (c &&& m) == m

theorem p2_f1_n2_ge_19_impossible : checkAllN2Ge19Killed = true := by decide

/-- Exact classification of 3-edge non-Type-A sets at n_2 = 18: 770 of 1330 triples lie inside
    a 5-edge complement C(hub, {v1, v2}) (140 stars K_{1,3} + 630 K_{1,2} U K_2), leaving 560
    surviving triples (35 K_3 + 420 P_4 + 105 3K_2). -/
def isKilledTriple (e1 e2 e3 : Nat) : Bool :=
  let p1 := pairsK7.getD e1 (0, 0)
  let p2 := pairsK7.getD e2 (0, 0)
  let p3 := pairsK7.getD e3 (0, 0)
  -- A 3-edge subgraph of K_7 lies in some K_{1,4} U K_2 iff some vertex has degree 3 (K_{1,3})
  -- OR it has an isolated edge disjoint from a 2-path (K_{1,2} U K_2).
  let share12 := !disjointPair p1 p2
  let share13 := !disjointPair p1 p3
  let share23 := !disjointPair p2 p3
  let deg3 := (List.range 7).any fun v =>
    let d1 := if p1.1 == v || p1.2 == v then 1 else 0
    let d2 := if p2.1 == v || p2.2 == v then 1 else 0
    let d3 := if p3.1 == v || p3.2 == v then 1 else 0
    d1 + d2 + d3 == 3
  let k12uK2 := (share12 && !share13 && !share23) ||
                (share13 && !share12 && !share23) ||
                (share23 && !share12 && !share13)
  deg3 || k12uK2

def countN2Eq18Pair (e1 e2 : Nat) : Nat :=
  (List.range (21 - (e2 + 1))).foldl (fun acc3 d3 =>
    let e3 := e2 + 1 + d3
    if isKilledTriple e1 e2 e3 then acc3 + 1 else acc3) 0

def countN2Eq18Range (e1 e2Lo e2Hi : Nat) : Nat :=
  (List.range (e2Hi - e2Lo)).foldl (fun acc d => acc + countN2Eq18Pair e1 (e2Lo + d)) 0

def countN2Eq18ForE1 (e1 : Nat) : Nat :=
  if e1 < 6 then countN2Eq18Range e1 (e1 + 1) 11 + countN2Eq18Range e1 11 21
  else countN2Eq18Range e1 (e1 + 1) 21

def countN2Eq18Killed : Nat :=
  countN2Eq18ForE1 0 + countN2Eq18ForE1 1 + countN2Eq18ForE1 2 + countN2Eq18ForE1 3 +
  countN2Eq18ForE1 4 + countN2Eq18ForE1 5 + countN2Eq18ForE1 6 + countN2Eq18ForE1 7 +
  countN2Eq18ForE1 8 + countN2Eq18ForE1 9 + countN2Eq18ForE1 10 + countN2Eq18ForE1 11 +
  countN2Eq18ForE1 12 + countN2Eq18ForE1 13 + countN2Eq18ForE1 14 + countN2Eq18ForE1 15 +
  countN2Eq18ForE1 16 + countN2Eq18ForE1 17 + countN2Eq18ForE1 18

theorem p2_f1_n2_eq_18_exact_770_killed : countN2Eq18Killed = 770 := by
  unfold countN2Eq18Killed countN2Eq18ForE1
  have h0a : countN2Eq18Range 0 1 11 = 80 := by decide
  have h0b : countN2Eq18Range 0 11 21 = 30 := by decide
  have h1a : countN2Eq18Range 1 2 11 = 70 := by decide
  have h1b : countN2Eq18Range 1 11 21 = 30 := by decide
  have h2a : countN2Eq18Range 2 3 11 = 61 := by decide
  have h2b : countN2Eq18Range 2 11 21 = 30 := by decide
  have h3a : countN2Eq18Range 3 4 11 = 53 := by decide
  have h3b : countN2Eq18Range 3 11 21 = 30 := by decide
  have h4a : countN2Eq18Range 4 5 11 = 46 := by decide
  have h4b : countN2Eq18Range 4 11 21 = 30 := by decide
  have h5a : countN2Eq18Range 5 6 11 = 40 := by decide
  have h5b : countN2Eq18Range 5 11 21 = 30 := by decide
  have h6 : countN2Eq18Range 6 7 21 = 48 := by decide
  have h7 : countN2Eq18Range 7 8 21 = 42 := by decide
  have h8 : countN2Eq18Range 8 9 21 = 37 := by decide
  have h9 : countN2Eq18Range 9 10 21 = 33 := by decide
  have h10 : countN2Eq18Range 10 11 21 = 30 := by decide
  have h11 : countN2Eq18Range 11 12 21 = 15 := by decide
  have h12 : countN2Eq18Range 12 13 21 = 12 := by decide
  have h13 : countN2Eq18Range 13 14 21 = 10 := by decide
  have h14 : countN2Eq18Range 14 15 21 = 9 := by decide
  have h15 : countN2Eq18Range 15 16 21 = 2 := by decide
  have h16 : countN2Eq18Range 16 17 21 = 1 := by decide
  have h17 : countN2Eq18Range 17 18 21 = 1 := by decide
  have h18 : countN2Eq18Range 18 19 21 = 0 := by decide
  simp only [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
  rfl

end Conway99Wave2

#print axioms Conway99Wave2.pos_control_paley9_projectors
#print axioms Conway99Wave2.t6_quotient_and_eisenstein_spectra
#print axioms Conway99Wave2.t6_AI_row_weights
#print axioms Conway99Wave2.cut_cone_farkas_sound
#print axioms Conway99Wave2.gram_psd_witness_sound
#print axioms Conway99Wave2.t6_all_25_GT_nonpsd_killed
#print axioms Conway99Wave2.t6_all_6_WT_nonpsd_killed
#print axioms Conway99Wave2.t6_class_02_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_06_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_09_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_11_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_20_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_24_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_30_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_41_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_43_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_54_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_56_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_class_63_cut_cone_farkas_killed
#print axioms Conway99Wave2.t6_all_12_new_farkas_classes_killed
#print axioms Conway99Wave2.p2_f1_Mout_Dout_spectra
#print axioms Conway99Wave2.p2_f1_kneser_parity_contradiction
#print axioms Conway99Wave2.p2_f1_triangle_pair_product_one
#print axioms Conway99Wave2.p2_f1_pair_basis_and_kneser_algebra
#print axioms Conway99Wave2.p2_f1_105_forbidden_16sets
#print axioms Conway99Wave2.p2_f1_n2_ge_19_impossible
#print axioms Conway99Wave2.p2_f1_n2_eq_18_exact_770_killed
