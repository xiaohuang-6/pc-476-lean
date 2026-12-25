import Mathlib

open scoped BigOperators Matrix

namespace PC476

abbrev Site (L : ℕ) := Fin 3 → ZMod L
abbrev Mode (L : ℕ) := Site L × Fin 2
abbrev Occupation (L : ℕ) := Finset (Mode L)
abbrev Sector (L N : ℕ) := {s : Occupation L // s.card = N}

variable {L N : ℕ} [NeZero L]

/-- A fixed enumeration determines the sign convention for the occupation basis. -/
noncomputable def modeRank (p : Mode L) : Fin (Fintype.card (Mode L)) :=
  Fintype.equivFin (Mode L) p

abbrev ModePair (L : ℕ) [NeZero L] :=
  {p : Mode L × Mode L // modeRank p.1 < modeRank p.2}

/-- The usual fermionic annihilator, with matrix indices in output, input order. -/
noncomputable def annihilate (p : Mode L) : Matrix (Occupation L) (Occupation L) ℂ :=
  Matrix.of fun output input =>
    if p ∈ input ∧ output = input.erase p then
      (-1 : ℂ) ^ (input.filter fun q => modeRank q < modeRank p).card
    else 0

def forwardNeighbor (x : Site L) (axis : Fin 3) : Site L :=
  fun j => x j + if j = axis then 1 else 0

noncomputable def kinetic (t : ℝ) : Matrix (Occupation L) (Occupation L) ℂ :=
  (-t) • ∑ x : Site L, ∑ axis : Fin 3, ∑ spin : Fin 2,
    let a := annihilate (x, spin)
    let b := annihilate (forwardNeighbor x axis, spin)
    aᴴ * b + bᴴ * a

def restrictToSector (A : Matrix (Occupation L) (Occupation L) ℂ) :
    Matrix (Sector L N) (Sector L N) ℂ :=
  A.submatrix Subtype.val Subtype.val

noncomputable def siteCharge (x : Site L) : Matrix (Sector L N) (Sector L N) ℂ :=
  Matrix.diagonal fun s => ((s.val.filter fun p => p.1 = x).card : ℂ)

def ConservesSiteCharge (V : Matrix (Sector L N) (Sector L N) ℂ) : Prop :=
  ∀ x : Site L, Commute V (siteCharge x)

/-- Annihilation in the antisymmetric pair mode with coefficient vector `u`. -/
noncomputable def pairAnnihilator (u : ModePair L → ℂ) :
    Matrix (Occupation L) (Occupation L) ℂ :=
  ∑ p : ModePair L, u p • (annihilate p.val.2 * annihilate p.val.1)

noncomputable def gibbsWeight (β : ℝ) (H : Matrix (Sector L N) (Sector L N) ℂ) :
    Matrix (Sector L N) (Sector L N) ℂ :=
  NormedSpace.exp ((-β) • H)

/-- The quadratic form of the canonical two-particle density matrix. -/
noncomputable def pairExpectation (β : ℝ) (H : Matrix (Sector L N) (Sector L N) ℂ)
    (u : ModePair L → ℂ) : ℝ :=
  let W := gibbsWeight β H
  let B := pairAnnihilator u
  ((Matrix.trace (restrictToSector (Bᴴ * B) * W)) / Matrix.trace W).re

end PC476

namespace PC476Proof

open PC476
open scoped Matrix.Norms.Operator

noncomputable local instance (priority := 2000) matrixOpTop {m n : Type*} [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

noncomputable local instance (priority := 2000) matrixOpAddCommGroup {m n : Type*} [Fintype m] [Fintype n] :
    AddCommGroup (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toAddCommGroup

noncomputable local instance (priority := 2000) matrixOpModuleReal {m n : Type*} [Fintype m] [Fintype n] :
    Module ℝ (Matrix m n ℂ) :=
  Matrix.linftyOpNormedSpace.toModule

/-! ## Section 1: Elementary `ℓ²` Operator Norm Bounds -/

section OpNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def OpNormLe (A : Matrix ι ι ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ v : ι → ℂ, ∑ i, ‖A.mulVec v i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖v i‖ ^ 2

lemma l2_sq_nonneg (v : ι → ℂ) : 0 ≤ ∑ i, ‖v i‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cauchy_schwarz_dot (u v : ι → ℂ) :
    ‖dotProduct (star u) v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : ‖dotProduct (star u) v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i, star (u i) * v i‖
        ≤ ∑ i, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  calc ‖dotProduct (star u) v‖ ^ 2
      ≤ (∑ i, ‖u i‖ * ‖v i‖) ^ 2 := by nlinarith [norm_nonneg (dotProduct (star u) v)]
    _ ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := h2

lemma cauchy_schwarz_dot_le (u v : ι → ℂ) :
    ‖dotProduct (star u) v‖ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  rw [← Real.sqrt_mul (l2_sq_nonneg u)]
  exact Real.le_sqrt_of_sq_le (cauchy_schwarz_dot u v)

lemma dotProduct_star_mulVec (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    dotProduct (star u) (A.mulVec v) = dotProduct (star (Aᴴ.mulVec u)) v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma dotProduct_star_self_re (v : ι → ℂ) :
    (dotProduct (star v) v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (starRingEnd ℂ (v i) * v i).re = ‖v i‖ ^ 2
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma OpNormLe.zero : OpNormLe (0 : Matrix ι ι ℂ) 0 := by
  refine ⟨le_rfl, fun v => ?_⟩
  simp

lemma OpNormLe.one : OpNormLe (1 : Matrix ι ι ℂ) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  simp

lemma OpNormLe.mono {A : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (h : OpNormLe A c₁) (hc : c₁ ≤ c₂) :
    OpNormLe A c₂ := by
  refine ⟨le_trans h.1 hc, fun v => le_trans (h.2 v) ?_⟩
  exact mul_le_mul_of_nonneg_right (by nlinarith [h.1]) (l2_sq_nonneg v)

lemma OpNormLe.smul {A : Matrix ι ι ℂ} {c : ℝ} (h : OpNormLe A c) (z : ℂ) :
    OpNormLe (z • A) (‖z‖ * c) := by
  refine ⟨mul_nonneg (norm_nonneg z) h.1, fun v => ?_⟩
  calc ∑ i, ‖(z • A).mulVec v i‖ ^ 2
      = ∑ i, ‖z‖ ^ 2 * ‖A.mulVec v i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    _ = ‖z‖ ^ 2 * ∑ i, ‖A.mulVec v i‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ‖z‖ ^ 2 * (c ^ 2 * ∑ i, ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h.2 v) (sq_nonneg _)
    _ = (‖z‖ * c) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by ring

lemma OpNormLe.real_smul {A : Matrix ι ι ℂ} {c : ℝ} (h : OpNormLe A c) (r : ℝ) :
    OpNormLe (r • A) (|r| * c) := by
  have heq : r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [heq]
  simpa [Complex.norm_real] using h.smul (r : ℂ)

lemma OpNormLe.mul {A B : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (hA : OpNormLe A c₁) (hB : OpNormLe B c₂) :
    OpNormLe (A * B) (c₁ * c₂) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc ∑ i, ‖A.mulVec (B.mulVec v) i‖ ^ 2
      ≤ c₁ ^ 2 * ∑ i, ‖B.mulVec v i‖ ^ 2 := hA.2 _
    _ ≤ c₁ ^ 2 * (c₂ ^ 2 * ∑ i, ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg _)
    _ = (c₁ * c₂) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by ring

lemma OpNormLe.add {A B : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (hA : OpNormLe A c₁) (hB : OpNormLe B c₂) :
    OpNormLe (A + B) (c₁ + c₂) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  set u := A.mulVec v
  set w := B.mulVec v
  have hcross : (dotProduct (star u) w).re ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) :=
    le_trans (Complex.re_le_norm _) (cauchy_schwarz_dot_le u w)
  have hexp : ∑ i, ‖(A + B).mulVec v i‖ ^ 2 =
      ∑ i, ‖u i‖ ^ 2 + ∑ i, ‖w i‖ ^ 2 + 2 * (dotProduct (star u) w).re := by
    rw [Matrix.add_mulVec]
    have hpt : ∀ i, ‖u i + w i‖ ^ 2 = ‖u i‖ ^ 2 + ‖w i‖ ^ 2 + 2 * (star (u i) * w i).re := by
      intro i
      change ‖u i + w i‖ ^ 2 = ‖u i‖ ^ 2 + ‖w i‖ ^ 2 + 2 * (starRingEnd ℂ (u i) * w i).re
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    change ∑ i, ‖u i + w i‖ ^ 2 = _
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, Pi.star_apply, Complex.re_sum]
  have hsu : Real.sqrt (∑ i, ‖u i‖ ^ 2) ≤ c₁ * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    rw [← Real.sqrt_sq hA.1, ← Real.sqrt_mul (sq_nonneg c₁)]
    exact Real.sqrt_le_sqrt (hA.2 v)
  have hsw : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ c₂ * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    rw [← Real.sqrt_sq hB.1, ← Real.sqrt_mul (sq_nonneg c₂)]
    exact Real.sqrt_le_sqrt (hB.2 v)
  have hprod : Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤
      c₁ * c₂ * ∑ i, ‖v i‖ ^ 2 := by
    calc Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2)
        ≤ (c₁ * Real.sqrt (∑ i, ‖v i‖ ^ 2)) * (c₂ * Real.sqrt (∑ i, ‖v i‖ ^ 2)) :=
          mul_le_mul hsu hsw (Real.sqrt_nonneg _) (mul_nonneg hA.1 (Real.sqrt_nonneg _))
      _ = c₁ * c₂ * (Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2)) := by ring
      _ = c₁ * c₂ * ∑ i, ‖v i‖ ^ 2 := by rw [Real.mul_self_sqrt (l2_sq_nonneg v)]
  nlinarith [hA.2 v, hB.2 v]

lemma OpNormLe.neg {A : Matrix ι ι ℂ} {c : ℝ} (h : OpNormLe A c) : OpNormLe (-A) c := by
  have heq : -A = (-1 : ℂ) • A := by simp
  rw [heq]
  simpa using h.smul (-1 : ℂ)

lemma OpNormLe.sub {A B : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (hA : OpNormLe A c₁) (hB : OpNormLe B c₂) :
    OpNormLe (A - B) (c₁ + c₂) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

lemma OpNormLe.sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) (c : α → ℝ)
    (h : ∀ a ∈ s, OpNormLe (f a) (c a)) : OpNormLe (∑ a ∈ s, f a) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OpNormLe.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma OpNormLe.conjTranspose {A : Matrix ι ι ℂ} {c : ℝ} (h : OpNormLe A c) :
    OpNormLe Aᴴ c := by
  refine ⟨h.1, fun v => ?_⟩
  set w := Aᴴ.mulVec v
  by_cases hw : ∑ i, ‖w i‖ ^ 2 = 0
  · rw [hw]; exact mul_nonneg (sq_nonneg c) (l2_sq_nonneg v)
  · have h1 : ∑ i, ‖w i‖ ^ 2 = (dotProduct (star (A.mulVec w)) v).re := by
      rw [← dotProduct_star_self_re w]
      congr 1
      change dotProduct (star w) (Aᴴ.mulVec v) = _
      rw [dotProduct_star_mulVec, Matrix.conjTranspose_conjTranspose]
    have h2 : (dotProduct (star (A.mulVec w)) v).re ≤
        Real.sqrt (∑ i, ‖A.mulVec w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) :=
      le_trans (Complex.re_le_norm _) (cauchy_schwarz_dot_le _ _)
    have h3 : Real.sqrt (∑ i, ‖A.mulVec w i‖ ^ 2) ≤ c * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
      rw [← Real.sqrt_sq h.1, ← Real.sqrt_mul (sq_nonneg c)]
      exact Real.sqrt_le_sqrt (h.2 w)
    have h4 : ∑ i, ‖w i‖ ^ 2 ≤ c * Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
      calc ∑ i, ‖w i‖ ^ 2
          = (dotProduct (star (A.mulVec w)) v).re := h1
        _ ≤ Real.sqrt (∑ i, ‖A.mulVec w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := h2
        _ ≤ (c * Real.sqrt (∑ i, ‖w i‖ ^ 2)) * Real.sqrt (∑ i, ‖v i‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    have h5 : (∑ i, ‖w i‖ ^ 2) ^ 2 ≤ c ^ 2 * (∑ i, ‖w i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
      have hsq := sq_le_sq' (by nlinarith [l2_sq_nonneg w, h4]) h4
      calc (∑ i, ‖w i‖ ^ 2) ^ 2
          ≤ (c * Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2)) ^ 2 := hsq
        _ = c ^ 2 * (Real.sqrt (∑ i, ‖w i‖ ^ 2) ^ 2) * (Real.sqrt (∑ i, ‖v i‖ ^ 2) ^ 2) := by ring
        _ = c ^ 2 * (∑ i, ‖w i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
            rw [Real.sq_sqrt (l2_sq_nonneg w), Real.sq_sqrt (l2_sq_nonneg v)]
    have hwpos : 0 < ∑ i, ‖w i‖ ^ 2 := lt_of_le_of_ne (l2_sq_nonneg w) (Ne.symm hw)
    have hstep : (∑ i, ‖w i‖ ^ 2) * (∑ i, ‖w i‖ ^ 2) ≤ (∑ i, ‖w i‖ ^ 2) * (c ^ 2 * ∑ i, ‖v i‖ ^ 2) := by
      nlinarith [h5]
    exact le_of_mul_le_mul_left hstep hwpos

lemma OpNormLe.eq_zero_of_zero {A : Matrix ι ι ℂ} (h : OpNormLe A 0) : A = 0 := by
  ext i j
  have hv := h.2 (Pi.single j 1)
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at hv
  have hi : ‖A.mulVec (Pi.single j 1) i‖ ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun k => ‖A.mulVec (Pi.single j 1) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)) hv
  have heq : A.mulVec (Pi.single j 1) i = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq] at hi
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A i j)])

lemma OpNormLe.of_diagonal {d : ι → ℂ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, ‖d i‖ ≤ c) :
    OpNormLe (Matrix.diagonal d) c := by
  refine ⟨hc, fun v => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hd i, norm_nonneg (d i)]) (sq_nonneg _)

lemma OpNormLe.of_unitary {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) : OpNormLe U 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  have h : ∑ i, ‖U.mulVec v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [← dotProduct_star_self_re (U.mulVec v), ← dotProduct_star_self_re v]
    congr 1
    rw [dotProduct_star_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  simp [h]

lemma OpNormLe.of_sq_diagonal_le_one {A : Matrix ι ι ℂ} {d : ι → ℝ}
    (hsq : Aᴴ * A = Matrix.diagonal fun i => (d i : ℂ)) (hd : ∀ i, d i ≤ 1) :
    OpNormLe A 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  have h : ∑ i, ‖A.mulVec v i‖ ^ 2 = ∑ i, d i * ‖v i‖ ^ 2 := by
    rw [← dotProduct_star_self_re (A.mulVec v), dotProduct_star_mulVec, Matrix.mulVec_mulVec, hsq]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : star ((d i : ℂ) * v i) * v i = (d i : ℂ) * (v i * starRingEnd ℂ (v i)) := by
      change starRingEnd ℂ ((d i : ℂ) * v i) * v i = _
      simp [map_mul]; ring
    rw [this, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [h, one_pow, one_mul]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hd i, sq_nonneg ‖v i‖]

lemma OpNormLe.of_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {c : ℝ} (h : OpNormLe A c) {f : κ → ι} (hf : Function.Injective f) :
    OpNormLe (A.submatrix f f) c := by
  refine ⟨h.1, fun v => ?_⟩
  let w : ι → ℂ := fun i => if hi : ∃ k : κ, f k = i then v hi.choose else 0
  have hw_apply : ∀ k : κ, w (f k) = v k := fun k => by
    have hk : ∃ k', f k' = f k := ⟨k, rfl⟩
    simp only [w, hk, ↓reduceDIte]
    exact congrArg v (hf hk.choose_spec)
  have hmul : ∀ k : κ, (A.submatrix f f).mulVec v k = A.mulVec w (f k) := fun k => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hsum : ∑ i : ι, A (f k) i * w i = ∑ i ∈ Finset.univ.image f, A (f k) i * w i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hne : ¬ ∃ k' : κ, f k' = i := by
        intro ⟨k', hk'⟩; exact hi (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, hk'⟩)
      simp [w, hne]
    rw [hsum, Finset.sum_image (fun a _ b _ hab => hf hab)]
    refine Finset.sum_congr rfl fun k' _ => by rw [hw_apply]
  have hle1 : ∑ k : κ, ‖(A.submatrix f f).mulVec v k‖ ^ 2 ≤ ∑ i : ι, ‖A.mulVec w i‖ ^ 2 := by
    calc ∑ k : κ, ‖(A.submatrix f f).mulVec v k‖ ^ 2
        = ∑ k : κ, ‖A.mulVec w (f k)‖ ^ 2 := Finset.sum_congr rfl fun k _ => by rw [hmul]
      _ = ∑ i ∈ Finset.univ.image f, ‖A.mulVec w i‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
      _ ≤ ∑ i : ι, ‖A.mulVec w i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have heq2 : ∑ i : ι, ‖w i‖ ^ 2 = ∑ k : κ, ‖v k‖ ^ 2 := by
    calc ∑ i : ι, ‖w i‖ ^ 2
        = ∑ i ∈ Finset.univ.image f, ‖w i‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hne : ¬ ∃ k' : κ, f k' = i := by
            intro ⟨k', hk'⟩; exact hi (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, hk'⟩)
          simp [w, hne]
      _ = ∑ k : κ, ‖w (f k)‖ ^ 2 := Finset.sum_image (fun a _ b _ hab => hf hab)
      _ = ∑ k : κ, ‖v k‖ ^ 2 := Finset.sum_congr rfl fun k _ => by rw [hw_apply]
  calc ∑ k : κ, ‖(A.submatrix f f).mulVec v k‖ ^ 2
      ≤ ∑ i : ι, ‖A.mulVec w i‖ ^ 2 := hle1
    _ ≤ c ^ 2 * ∑ i : ι, ‖w i‖ ^ 2 := h.2 w
    _ = c ^ 2 * ∑ k : κ, ‖v k‖ ^ 2 := by rw [heq2]

lemma OpNormLe.entry_norm_le {A : Matrix ι ι ℂ} {c : ℝ} (h : OpNormLe A c) (i j : ι) :
    ‖A i j‖ ≤ c := by
  have hv := h.2 (Pi.single j 1)
  have hsum1 : ∑ k : ι, ‖Pi.single (M := fun _ => ℂ) j 1 k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h'; exact absurd (Finset.mem_univ j) h'
  rw [hsum1, mul_one] at hv
  have hi : ‖A.mulVec (Pi.single j 1) i‖ ^ 2 ≤ c ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun k => ‖A.mulVec (Pi.single j 1) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)) hv
  have heq : A.mulVec (Pi.single j 1) i = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq] at hi
  nlinarith [norm_nonneg (A i j), h.1]

lemma OpNormLe.quad_norm_le {A : Matrix ι ι ℂ} {c : ℝ} (h : OpNormLe A c) (v : ι → ℂ) :
    ‖dotProduct (star v) (A.mulVec v)‖ ≤ c * ∑ i, ‖v i‖ ^ 2 := by
  calc ‖dotProduct (star v) (A.mulVec v)‖
      ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖A.mulVec v i‖ ^ 2) :=
        cauchy_schwarz_dot_le v (A.mulVec v)
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * (c * Real.sqrt (∑ i, ‖v i‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq h.1, ← Real.sqrt_mul (sq_nonneg c)]
        exact Real.sqrt_le_sqrt (h.2 v)
    _ = c * (Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2)) := by ring
    _ = c * ∑ i, ‖v i‖ ^ 2 := by rw [Real.mul_self_sqrt (l2_sq_nonneg v)]

lemma OpNormLe.exists_bound (A : Matrix ι ι ℂ) : ∃ c : ℝ, OpNormLe A c := by
  refine ⟨Real.sqrt (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2), Real.sqrt_nonneg _, fun v => ?_⟩
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := cauchy_schwarz_dot (fun j => star (A i j)) v
  simpa [Matrix.mulVec, dotProduct, Pi.star_apply, star_star, norm_star] using h

end OpNorm

/-! ## Section 2: Spectral Exponential, Peierls–Bogoliubov, and Hadamard Three-Lines -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exp_conj_unitary (U : Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    NormedSpace.exp (U.val * D * U.valᴴ) = U.val * NormedSpace.exp D * U.valᴴ := by
  let u : (Matrix ι ι ℂ)ˣ :=
    { val := U.val
      inv := U.valᴴ
      val_inv := Matrix.mem_unitaryGroup_iff.mp U.2
      inv_val := Matrix.mem_unitaryGroup_iff'.mp U.2 }
  exact NormedSpace.exp_units_conj u D

lemma spectral_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = hH.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      hH.eigenvectorUnitary.valᴴ := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  change H = hH.eigenvectorUnitary.val *
    Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
    star hH.eigenvectorUnitary.val at h
  rwa [Matrix.star_eq_conjTranspose] at h

lemma exp_smul_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) =
      hH.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => Complex.exp (z * (hH.eigenvalues i : ℂ))) *
        hH.eigenvectorUnitary.valᴴ := by
  have hsmul : z • H = hH.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => z * (hH.eigenvalues i : ℂ)) *
      hH.eigenvectorUnitary.valᴴ := by
    conv_lhs => rw [spectral_eq hH]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hsmul, exp_conj_unitary]
  have hexp_d : NormedSpace.exp (Matrix.diagonal fun i => z * (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal fun i => Complex.exp (z * (hH.eigenvalues i : ℂ)) := by
    let D := Matrix.diagonal fun i => z * (hH.eigenvalues i : ℂ)
    have hD : HasSum (fun n : ℕ => (n.factorial : ℚ)⁻¹ • D ^ n) (NormedSpace.exp D) := by
      have hs := NormedSpace.expSeries_summable' (𝕂 := ℚ) D
      rw [NormedSpace.exp_eq_tsum_rat]; exact hs.hasSum
    ext i j
    have hle : ∀ M : Matrix ι ι ℂ, ‖M i j‖ ≤ ‖M‖ := fun M => by
      rw [Matrix.linfty_opNorm_def]
      have h1 : ‖M i j‖ ≤ ∑ k : ι, ‖M i k‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ k : ι, ‖M i k‖₊ : NNReal) ≤ Finset.univ.sup fun r => ∑ k : ι, ‖M r k‖₊ :=
        Finset.le_sup (f := fun r => ∑ k : ι, ‖M r k‖₊) (Finset.mem_univ i)
      exact le_trans h1 (by simpa [NNReal.coe_sum] using (NNReal.coe_le_coe.mpr h2))
    have hev : Continuous (fun M : Matrix ι ι ℂ => M i j) :=
      Metric.continuous_iff.mpr fun M ε hε =>
        ⟨ε, hε, fun M' h => lt_of_le_of_lt (by simpa [dist_eq_norm] using hle (M' - M)) h⟩
    have ht1 : Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial : ℚ)⁻¹ • D ^ n) i j)
        Filter.atTop (nhds (NormedSpace.exp D i j)) := by
      have ht := (hev.tendsto (NormedSpace.exp D)).comp hD.tendsto_sum_nat
      refine ht.congr fun N => by simp [Matrix.sum_apply]
    have hterm : ∀ n : ℕ, ((n.factorial : ℚ)⁻¹ • D ^ n) i j =
        if i = j then (n.factorial : ℚ)⁻¹ • (z * (hH.eigenvalues i : ℂ)) ^ n else 0 := fun n => by
      dsimp only [D]; rw [Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply]
      split_ifs <;> simp
    simp_rw [hterm] at ht1
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq] at ht1 ⊢
      have h2 : HasSum (fun n : ℕ => (n.factorial : ℚ)⁻¹ • (z * (hH.eigenvalues i : ℂ)) ^ n)
          (Complex.exp (z * (hH.eigenvalues i : ℂ))) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℚ) (z * (hH.eigenvalues i : ℂ))).hasSum
      exact tendsto_nhds_unique ht1 h2.tendsto_sum_nat
    · simp only [if_neg hij, Finset.sum_const_zero, Matrix.diagonal_apply_ne _ hij] at ht1 ⊢
      exact tendsto_nhds_unique ht1 tendsto_const_nhds
  rw [hexp_d]

lemma exp_add_smul_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (w₁ w₂ : ℂ) :
    NormedSpace.exp (w₁ • H) * NormedSpace.exp (w₂ • H) =
      NormedSpace.exp ((w₁ + w₂) • H) := by
  rw [exp_smul_hermitian hH w₁, exp_smul_hermitian hH w₂, exp_smul_hermitian hH (w₁ + w₂)]
  have hU : hH.eigenvectorUnitary.valᴴ * hH.eigenvectorUnitary.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let d₁ := fun i => Complex.exp (w₁ * (hH.eigenvalues i : ℂ))
  let d₂ := fun i => Complex.exp (w₂ * (hH.eigenvalues i : ℂ))
  calc hH.eigenvectorUnitary.val * Matrix.diagonal d₁ * hH.eigenvectorUnitary.valᴴ *
        (hH.eigenvectorUnitary.val * Matrix.diagonal d₂ * hH.eigenvectorUnitary.valᴴ)
      = hH.eigenvectorUnitary.val * (Matrix.diagonal d₁ *
          (hH.eigenvectorUnitary.valᴴ * hH.eigenvectorUnitary.val) *
          Matrix.diagonal d₂) * hH.eigenvectorUnitary.valᴴ := by simp [Matrix.mul_assoc]
    _ = hH.eigenvectorUnitary.val * (Matrix.diagonal d₁ * Matrix.diagonal d₂) *
          hH.eigenvectorUnitary.valᴴ := by rw [hU, Matrix.mul_one]
    _ = _ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases h : i = j
        · subst h; simp only [d₁, d₂, Matrix.diagonal_apply_eq, ← Complex.exp_add, add_mul]
        · simp [h]

lemma exp_real_smul_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    NormedSpace.exp (r • H) =
      hH.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (Real.exp (r * hH.eigenvalues i) : ℂ)) *
        hH.eigenvectorUnitary.valᴴ := by
  have heq : r • H = (r : ℂ) • H := by ext i j; simp [Complex.real_smul]
  rw [heq, exp_smul_hermitian hH (r : ℂ)]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Complex.ofReal_exp, Complex.ofReal_mul]
  · simp [h]

lemma exp_real_smul_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (NormedSpace.exp (r • H)).IsHermitian := by
  rw [exp_real_smul_hermitian hH r]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  have hd : star (fun i => (Real.exp (r * hH.eigenvalues i) : ℂ)) =
      fun i => (Real.exp (r * hH.eigenvalues i) : ℂ) := by
    ext i; simp [Complex.star_def, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [hd, Matrix.mul_assoc]

lemma opNormLe_exp_imag_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (y : ℝ) :
    OpNormLe (NormedSpace.exp ((Complex.I * (y : ℂ)) • H)) 1 := by
  rw [exp_smul_hermitian hH (Complex.I * y)]
  have hU1 : OpNormLe hH.eigenvectorUnitary.val 1 :=
    OpNormLe.of_unitary (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hU2 : OpNormLe hH.eigenvectorUnitary.valᴴ 1 := hU1.conjTranspose
  have hD : OpNormLe (Matrix.diagonal fun i => Complex.exp (Complex.I * y * hH.eigenvalues i)) 1 := by
    refine OpNormLe.of_diagonal zero_le_one fun i => ?_
    have : Complex.I * (y : ℂ) * (hH.eigenvalues i : ℂ) = ((y * hH.eigenvalues i : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  simpa using (hU1.mul hD).mul hU2

lemma trace_exp_real_smul_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    Matrix.trace (NormedSpace.exp (r • H)) =
      ∑ i : ι, (Real.exp (r * hH.eigenvalues i) : ℂ) := by
  rw [exp_real_smul_hermitian hH r, Matrix.trace_mul_cycle]
  have hU : hH.eigenvectorUnitary.valᴴ * hH.eigenvectorUnitary.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma trace_exp_neg_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Matrix.trace (NormedSpace.exp (-H)) = ∑ i : ι, (Real.exp (-hH.eigenvalues i) : ℂ) := by
  have := trace_exp_real_smul_eq hH (-1)
  simpa using this

lemma trace_exp_neg_re {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (Matrix.trace (NormedSpace.exp (-H))).re = ∑ i : ι, Real.exp (-hH.eigenvalues i) := by
  rw [trace_exp_neg_eq hH, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

lemma trace_exp_neg_im {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (Matrix.trace (NormedSpace.exp (-H))).im = 0 := by
  rw [trace_exp_neg_eq hH, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => Complex.ofReal_im _

lemma trace_exp_neg_pos [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    0 < (Matrix.trace (NormedSpace.exp (-H))).re := by
  rw [trace_exp_neg_re hH]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

lemma unitary_row_sq_sum (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j : ι, ‖U.val i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖U.val i j‖ ^ 2 = (U.val i j * starRingEnd ℂ (U.val i j)).re
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma unitary_col_sq_sum (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i : ι, ‖U.val i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) j) j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖U.val i j‖ ^ 2 = (starRingEnd ℂ (U.val i j) * U.val i j).re
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Peierls–Bogoliubov inequality via two applications of Jensen's inequality for `exp`. -/
lemma peierls_bogoliubov [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (NormedSpace.exp A)).re *
      Real.exp ((Matrix.trace (B * NormedSpace.exp A)).re / (Matrix.trace (NormedSpace.exp A)).re) ≤
      (Matrix.trace (NormedSpace.exp (A + B))).re := by
  have hAB : (A + B).IsHermitian := hA.add hB
  set U := hA.eigenvectorUnitary
  set V := hAB.eigenvectorUnitary
  set W : Matrix ι ι ℂ := U.valᴴ * V.val
  have hU_mul : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU_mul' : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hW : W ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (U.valᴴ * V.val) * (U.valᴴ * V.val)ᴴ = 1
    have hV_mul : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V.val, hV_mul, Matrix.one_mul, hU_mul]
  have htrA : (Matrix.trace (NormedSpace.exp A)).re = ∑ i : ι, Real.exp (hA.eigenvalues i) := by
    have h1 := trace_exp_real_smul_eq hA 1
    rw [one_smul] at h1
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [one_mul, Complex.ofReal_re]
  have htrA_pos : 0 < (Matrix.trace (NormedSpace.exp A)).re := by
    rw [htrA]; exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have htrAB : (Matrix.trace (NormedSpace.exp (A + B))).re =
      ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 * Real.exp (hAB.eigenvalues j) := by
    have h1 : (Matrix.trace (NormedSpace.exp (A + B))).re =
        ∑ j : ι, Real.exp (hAB.eigenvalues j) := by
      have ht := trace_exp_real_smul_eq hAB 1
      rw [one_smul] at ht
      rw [ht, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [one_mul, Complex.ofReal_re]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, unitary_col_sq_sum ⟨W, hW⟩ j, one_mul]
  have hdiag : ∀ i : ι,
      ∑ j : ι, ‖W i j‖ ^ 2 * hAB.eigenvalues j =
        hA.eigenvalues i + ((U.valᴴ * B * U.val) i i).re := fun i => by
    have hspecAB := spectral_eq hAB
    have hspecA := spectral_eq hA
    have hconj : U.valᴴ * (A + B) * U.val =
        W * Matrix.diagonal (fun j => (hAB.eigenvalues j : ℂ)) * Wᴴ := by
      have hWh : Wᴴ = V.valᴴ * U.val := by
        simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc U.valᴴ * (A + B) * U.val
          = U.valᴴ * (V.val * Matrix.diagonal (fun j => (hAB.eigenvalues j : ℂ)) * V.valᴴ) * U.val :=
            congrArg (fun M => U.valᴴ * M * U.val) hspecAB
        _ = (U.valᴴ * V.val) * Matrix.diagonal (fun j => (hAB.eigenvalues j : ℂ)) * (V.valᴴ * U.val) := by
            simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j => (hAB.eigenvalues j : ℂ)) * Wᴴ := by
            rw [hWh]
    have hconjA : U.valᴴ * A * U.val = Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
      conv_lhs => rw [hspecA]
      rw [Matrix.mul_assoc U.valᴴ, Matrix.mul_assoc, hU_mul, Matrix.mul_one,
        ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    have hii := congrFun (congrFun hconj i) i
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hconjA, Matrix.diagonal_apply_eq] at hii
    have hre := congrArg Complex.re hii
    rw [Complex.add_re, Complex.ofReal_re] at hre
    rw [hre]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    change ((W i j * (hAB.eigenvalues j : ℂ)) * starRingEnd ℂ (W i j)).re = _
    have : W i j * (hAB.eigenvalues j : ℂ) * starRingEnd ℂ (W i j) =
        (hAB.eigenvalues j : ℂ) * (W i j * starRingEnd ℂ (W i j)) := by ring
    rw [this, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  have htrB : (Matrix.trace (B * NormedSpace.exp A)).re =
      ∑ i : ι, Real.exp (hA.eigenvalues i) * ((U.valᴴ * B * U.val) i i).re := by
    have h1 : NormedSpace.exp A =
        U.val * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) * U.valᴴ := by
      simpa using exp_real_smul_hermitian hA 1
    rw [h1]
    have hcyc : Matrix.trace (B * (U.val * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) * U.valᴴ)) =
        Matrix.trace ((U.valᴴ * B * U.val) * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ))) := by
      rw [show B * (U.val * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) * U.valᴴ) =
          (B * U.val * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ))) * U.valᴴ by
          simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
      congr 1; simp [Matrix.mul_assoc]
    rw [hcyc]
    set M := U.valᴴ * B * U.val
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (M i i), Complex.re_ofReal_mul]
  -- Jensen step 1
  have hstep1 : ∀ i : ι,
      Real.exp (hA.eigenvalues i + ((U.valᴴ * B * U.val) i i).re) ≤
        ∑ j : ι, ‖W i j‖ ^ 2 * Real.exp (hAB.eigenvalues j) := fun i => by
    rw [← hdiag i]
    have hj := convexOn_exp.map_sum_le
      (t := Finset.univ) (w := fun j => ‖W i j‖ ^ 2) (p := fun j => hAB.eigenvalues j)
      (fun j _ => sq_nonneg _)
      (unitary_row_sq_sum ⟨W, hW⟩ i)
      (fun _ _ => Set.mem_univ _)
    simpa [smul_eq_mul] using hj
  -- Jensen step 2
  set Z := (Matrix.trace (NormedSpace.exp A)).re
  set p : ι → ℝ := fun i => Real.exp (hA.eigenvalues i) / Z
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => div_nonneg (Real.exp_pos _).le htrA_pos.le
  have hp_sum : ∑ i : ι, p i = 1 := by
    rw [← Finset.sum_div, ← htrA, div_self htrA_pos.ne']
  have hj2 := convexOn_exp.map_sum_le
    (t := Finset.univ) (w := p) (p := fun i => ((U.valᴴ * B * U.val) i i).re)
    (fun i _ => hp_nonneg i) hp_sum (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj2
  have harg : ∑ i : ι, p i * ((U.valᴴ * B * U.val) i i).re =
      (Matrix.trace (B * NormedSpace.exp A)).re / Z := by
    rw [htrB, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by simp only [p]; ring
  rw [harg] at hj2
  calc Z * Real.exp ((Matrix.trace (B * NormedSpace.exp A)).re / Z)
      ≤ Z * ∑ i : ι, p i * Real.exp (((U.valᴴ * B * U.val) i i).re) :=
        mul_le_mul_of_nonneg_left hj2 htrA_pos.le
    _ = ∑ i : ι, Real.exp (hA.eigenvalues i) * Real.exp (((U.valᴴ * B * U.val) i i).re) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [p]; field_simp [htrA_pos.ne']
    _ = ∑ i : ι, Real.exp (hA.eigenvalues i + ((U.valᴴ * B * U.val) i i).re) :=
        Finset.sum_congr rfl fun i _ => (Real.exp_add _ _).symm
    _ ≤ ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 * Real.exp (hAB.eigenvalues j) :=
        Finset.sum_le_sum fun i _ => hstep1 i
    _ = (Matrix.trace (NormedSpace.exp (A + B))).re := htrAB.symm

lemma trace_exp_neg_le_of_opNormLe [Nonempty ι] {H₁ H₂ : Matrix ι ι ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) {c : ℝ} (hc : OpNormLe (H₁ - H₂) c) :
    (Matrix.trace (NormedSpace.exp (-H₁))).re ≤
      Real.exp c * (Matrix.trace (NormedSpace.exp (-H₂))).re := by
  have hpb := peierls_bogoliubov (A := -H₁) (B := H₁ - H₂) h₁.neg (h₁.sub h₂)
  have hsum : -H₁ + (H₁ - H₂) = -H₂ := by abel
  rw [hsum] at hpb
  set Z := (Matrix.trace (NormedSpace.exp (-H₁))).re
  have hZpos : 0 < Z := trace_exp_neg_pos h₁
  have htr : -c * Z ≤ (Matrix.trace ((H₁ - H₂) * NormedSpace.exp (-H₁))).re := by
    set U := h₁.eigenvectorUnitary
    have hexp : NormedSpace.exp (-H₁) =
        U.val * Matrix.diagonal (fun i => (Real.exp (-h₁.eigenvalues i) : ℂ)) * U.valᴴ := by
      simpa using exp_real_smul_hermitian h₁ (-1)
    have htr_eq : (Matrix.trace ((H₁ - H₂) * NormedSpace.exp (-H₁))).re =
        ∑ i : ι, Real.exp (-h₁.eigenvalues i) * ((U.valᴴ * (H₁ - H₂) * U.val) i i).re := by
      rw [hexp]
      have hcyc : Matrix.trace ((H₁ - H₂) * (U.val * Matrix.diagonal (fun i => (Real.exp (-h₁.eigenvalues i) : ℂ)) * U.valᴴ)) =
          Matrix.trace ((U.valᴴ * (H₁ - H₂) * U.val) * Matrix.diagonal (fun i => (Real.exp (-h₁.eigenvalues i) : ℂ))) := by
        rw [show (H₁ - H₂) * (U.val * Matrix.diagonal (fun i => (Real.exp (-h₁.eigenvalues i) : ℂ)) * U.valᴴ) =
            ((H₁ - H₂) * U.val * Matrix.diagonal (fun i => (Real.exp (-h₁.eigenvalues i) : ℂ))) * U.valᴴ by
            simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
        congr 1; simp [Matrix.mul_assoc]
      rw [hcyc]
      set M := U.valᴴ * (H₁ - H₂) * U.val
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (M i i), Complex.re_ofReal_mul]
    have hU1 : OpNormLe U.val 1 := OpNormLe.of_unitary (Matrix.mem_unitaryGroup_iff'.mp U.2)
    have hconj : OpNormLe (U.valᴴ * (H₁ - H₂) * U.val) c := by
      simpa using (hU1.conjTranspose.mul hc).mul hU1
    rw [htr_eq, show Z = ∑ i : ι, Real.exp (-h₁.eigenvalues i) from trace_exp_neg_re h₁,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hent := hconj.entry_norm_le i i
    have hre : -c ≤ ((U.valᴴ * (H₁ - H₂) * U.val) i i).re := by
      have := neg_le_of_abs_le (le_trans (Complex.abs_re_le_norm _) hent)
      linarith
    exact mul_le_mul_of_nonneg_left hre (Real.exp_pos _).le |>.trans_eq' (mul_comm _ _)
  have hdiv : -c ≤ (Matrix.trace ((H₁ - H₂) * NormedSpace.exp (-H₁))).re / Z := by
    rw [le_div_iff₀ hZpos]; exact htr
  have h1 : Z * Real.exp (-c) ≤ (Matrix.trace (NormedSpace.exp (-H₂))).re :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) hZpos.le) hpb
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le
  rw [← mul_assoc, mul_comm (Real.exp c) Z, mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one] at h2
  exact h2

/-- Hadamard three-lines lemma on the closed strip `0 ≤ Re w ≤ 1` for entire bounded functions. -/
lemma hadamard_three_lines {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {M : ℝ} (hM : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → ‖g w‖ ≤ M)
    (h0 : ∀ y : ℝ, ‖g (Complex.I * y)‖ ≤ 1)
    (h1 : ∀ y : ℝ, ‖g (1 + Complex.I * y)‖ ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ‖g x‖ ≤ 1 := by
  have hε : ∀ ε : ℝ, 0 < ε → ‖g x‖ ≤ Real.exp (ε * (1 - x ^ 2)) := by
    intro ε hεpos
    let h : ℂ → ℂ := fun w => g w * Complex.exp ((ε : ℂ) * (w ^ 2 - 1))
    have hh : Differentiable ℂ h :=
      hg.mul ((Complex.differentiable_exp.comp
        ((differentiable_const _).mul ((differentiable_pow 2).sub (differentiable_const 1)))))
    -- Choose height R so that M * exp(ε * (1 - R^2)) ≤ 1
    let R : ℝ := Real.sqrt (1 + max (Real.log (max M 1)) 0 / ε) + 1
    have hRpos : 0 < R := by positivity
    have hRbound : max M 0 * Real.exp (ε * (1 - R ^ 2)) ≤ 1 := by
      have hRsq : 1 + max (Real.log (max M 1)) 0 / ε ≤ R ^ 2 := by
        have hs := Real.sq_sqrt (show 0 ≤ 1 + max (Real.log (max M 1)) 0 / ε by positivity)
        nlinarith [Real.sqrt_nonneg (1 + max (Real.log (max M 1)) 0 / ε)]
      have hexp_arg : ε * (1 - R ^ 2) ≤ -Real.log (max M 1) := by
        have h1 : max (Real.log (max M 1)) 0 ≤ ε * (R ^ 2 - 1) := by
          have := mul_le_mul_of_nonneg_left (show max (Real.log (max M 1)) 0 / ε ≤ R ^ 2 - 1 by linarith) hεpos.le
          rwa [mul_div_cancel₀ _ hεpos.ne'] at this
        linarith [le_max_left (Real.log (max M 1)) 0]
      have hM1 : max M 0 ≤ max M 1 := max_le_max_left M zero_le_one
      have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      calc max M 0 * Real.exp (ε * (1 - R ^ 2))
          ≤ max M 1 * Real.exp (-Real.log (max M 1)) :=
            mul_le_mul hM1 (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le hpos.le
        _ = max M 1 * (max M 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log hpos]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    let U : Set ℂ := Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-R) R
    have hU_bdd : Bornology.IsBounded U := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1 + R, fun w hw => ?_⟩
      have hre : |w.re| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1.1], hw.1.2.le⟩
      have him : |w.im| ≤ R := abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 1 + R := add_le_add hre him
    have hfront : ∀ w ∈ frontier U, ‖h w‖ ≤ 1 := by
      intro w hw
      have hcl : w ∈ closure U := hw.1
      have hcl_eq : closure U = Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-R) R := by
        rw [Complex.closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
          closure_Ioo (by linarith : -R ≠ R)]
      have hint_eq : interior U = U := (isOpen_Ioo.reProdIm isOpen_Ioo).interior_eq
      rw [hcl_eq] at hcl
      have hnot : w ∉ U := by rw [← hint_eq]; exact hw.2
      have hre0 : 0 ≤ w.re := hcl.1.1
      have hre1 : w.re ≤ 1 := hcl.1.2
      have him0 : -R ≤ w.im := hcl.2.1
      have him1 : w.im ≤ R := hcl.2.2
      have hnorm_exp : ‖Complex.exp ((ε : ℂ) * (w ^ 2 - 1))‖ =
          Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) := by
        rw [Complex.norm_exp]
        congr 1
        simp [sq, Complex.mul_re]
      have hsq_cases : w.re = 0 ∨ w.re = 1 ∨ w.im = -R ∨ w.im = R := by
        by_contra hc
        push_neg at hc
        exact hnot ⟨⟨lt_of_le_of_ne hre0 hc.1.symm, lt_of_le_of_ne hre1 hc.2.1⟩,
          ⟨lt_of_le_of_ne him0 hc.2.2.1.symm, lt_of_le_of_ne him1 hc.2.2.2⟩⟩
      simp only [h, norm_mul, hnorm_exp]
      rcases hsq_cases with hr | hr | hi | hi
      · have hw_eq : w = Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hr]
        have hgi : ‖g (Complex.I * w.im)‖ ≤ 1 := h0 w.im
        rw [← hw_eq] at hgi
        have hexp_le : Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) ≤ 1 := by
          rw [hr, Real.exp_le_one_iff]; nlinarith [sq_nonneg w.im]
        calc ‖g w‖ * Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1))
            ≤ 1 * 1 := mul_le_mul hgi hexp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      · have hw_eq : w = 1 + Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hr]
        have hgi : ‖g (1 + Complex.I * w.im)‖ ≤ 1 := h1 w.im
        rw [← hw_eq] at hgi
        have hexp_le : Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) ≤ 1 := by
          rw [hr, Real.exp_le_one_iff]; nlinarith [sq_nonneg w.im]
        calc ‖g w‖ * Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1))
            ≤ 1 * 1 := mul_le_mul hgi hexp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      · have hle_exp : Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) ≤ Real.exp (ε * (1 - R ^ 2)) := by
          apply Real.exp_le_exp.mpr
          rw [hi]
          exact mul_le_mul_of_nonneg_left (by nlinarith) hεpos.le
        calc ‖g w‖ * Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1))
            ≤ max M 0 * Real.exp (ε * (1 - R ^ 2)) :=
              mul_le_mul (le_trans (hM w hre0 hre1) (le_max_left M 0)) hle_exp
                (Real.exp_pos _).le (le_max_right M 0)
          _ ≤ 1 := hRbound
      · have hle_exp : Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) ≤ Real.exp (ε * (1 - R ^ 2)) := by
          apply Real.exp_le_exp.mpr
          rw [hi]
          exact mul_le_mul_of_nonneg_left (by nlinarith) hεpos.le
        calc ‖g w‖ * Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1))
            ≤ max M 0 * Real.exp (ε * (1 - R ^ 2)) :=
              mul_le_mul (le_trans (hM w hre0 hre1) (le_max_left M 0)) hle_exp
                (Real.exp_pos _).le (le_max_right M 0)
          _ ≤ 1 := hRbound
    have hx_mem : (x : ℂ) ∈ closure U := by
      rw [Complex.closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
        closure_Ioo (by linarith : -R ≠ R)]
      exact ⟨⟨hx0, hx1⟩, ⟨by simp; linarith, by simp; exact hRpos.le⟩⟩
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd
      hh.diffContOnCl hfront hx_mem
    have hnorm_hx : ‖h x‖ = ‖g x‖ * Real.exp (ε * (x ^ 2 - 1)) := by
      simp only [h, norm_mul, Complex.norm_exp]
      congr 2; simp [sq, Complex.mul_re]
    rw [hnorm_hx] at hmax
    have hmul := mul_le_mul_of_nonneg_right hmax (Real.exp_pos (ε * (1 - x ^ 2))).le
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    simpa [show ε * (x ^ 2 - 1) + ε * (1 - x ^ 2) = 0 by ring] using hmul
  by_contra hlt
  push_neg at hlt
  have h1x : 0 < 1 - x ^ 2 ∨ 1 - x ^ 2 = 0 := by
    have : 0 ≤ 1 - x ^ 2 := by nlinarith
    exact lt_or_eq_of_le this |>.imp id Eq.symm
  rcases h1x with hpos | hzero
  · let ε : ℝ := Real.log ‖g x‖ / (2 * (1 - x ^ 2))
    have hlog_pos : 0 < Real.log ‖g x‖ := Real.log_pos hlt
    have hεpos : 0 < ε := div_pos hlog_pos (by linarith)
    have hle := hε ε hεpos
    have harg : ε * (1 - x ^ 2) = Real.log ‖g x‖ / 2 := by simp only [ε]; field_simp
    rw [harg] at hle
    have hstrict : Real.exp (Real.log ‖g x‖ / 2) < ‖g x‖ := by
      calc Real.exp (Real.log ‖g x‖ / 2)
          < Real.exp (Real.log ‖g x‖) := Real.exp_lt_exp.mpr (by linarith)
        _ = ‖g x‖ := Real.exp_log (lt_trans zero_lt_one hlt)
    linarith
  · have hle := hε 1 zero_lt_one
    rw [hzero, mul_zero, Real.exp_zero] at hle
    linarith

/-- Alternating chain product `B₀ e^{-z₀ H} B₁ e^{-z₁ H} ⋯`. -/
noncomputable def expChain (H : Matrix ι ι ℂ) : List (Matrix ι ι ℂ × ℂ) → Matrix ι ι ℂ
  | [] => 1
  | (B, z) :: rest => B * NormedSpace.exp ((-z) • H) * expChain H rest

lemma expChain_append (H : Matrix ι ι ℂ) (l₁ l₂ : List (Matrix ι ι ℂ × ℂ)) :
    expChain H (l₁ ++ l₂) = expChain H l₁ * expChain H l₂ := by
  induction l₁ with
  | nil => simp [expChain]
  | cons p rest ih => simp [expChain, ih, Matrix.mul_assoc]

lemma trace_expChain_le_one_aux [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∀ n : ℕ, ∀ ls : List (Matrix ι ι ℂ × ℂ),
      ls.length = n → ls ≠ [] →
      (∀ p ∈ ls, OpNormLe p.1 1) →
      (∀ p ∈ ls, 0 ≤ p.2.re) →
      (ls.map (fun p => p.2.re)).sum = 1 →
      ‖Matrix.trace (expChain H ls)‖ ≤ (Matrix.trace (NormedSpace.exp (-H))).re := by
  set Z := (Matrix.trace (NormedSpace.exp (-H))).re
  have hZpos : 0 < Z := trace_exp_neg_pos hH
  intro n
  induction n with
  | zero => intro ls hlen hne; exact absurd (List.eq_nil_of_length_eq_zero hlen) hne
  | succ n ih =>
    intro ls hlen hne hnorm hre hsum
    cases ls with
    | nil => contradiction
    | cons p₀ rest =>
      rcases p₀ with ⟨B₀, z₀⟩
      cases rest with
      | nil =>
        -- Base case: length 1, so z₀.re = 1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
        have hB₀ : OpNormLe B₀ 1 := hnorm (B₀, z₀) (by simp)
        have hU : OpNormLe hH.eigenvectorUnitary.val 1 :=
          OpNormLe.of_unitary (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
        have hUi : OpNormLe (NormedSpace.exp ((-(Complex.I * z₀.im)) • H)) 1 := by
          have := opNormLe_exp_imag_hermitian hH (-z₀.im)
          simpa [neg_mul] using this
        have hsplit : NormedSpace.exp ((-z₀) • H) =
            NormedSpace.exp ((-(Complex.I * z₀.im)) • H) * NormedSpace.exp (-H) := by
          rw [show -H = (-1 : ℂ) • H by simp, exp_add_smul_hermitian hH]
          have hz : z₀ = 1 + Complex.I * z₀.im := by apply Complex.ext <;> simp [hsum]
          exact congrArg (fun c : ℂ => NormedSpace.exp (c • H)) (by apply Complex.ext <;> simp [hsum])
        have hB' : OpNormLe (hH.eigenvectorUnitary.valᴴ * (B₀ *
            NormedSpace.exp ((-(Complex.I * z₀.im)) • H)) * hH.eigenvectorUnitary.val) 1 := by
          simpa using (hU.conjTranspose.mul (hB₀.mul hUi)).mul hU
        have htr_eq : Matrix.trace (expChain H [(B₀, z₀)]) =
            ∑ i : ι, (hH.eigenvectorUnitary.valᴴ * (B₀ *
              NormedSpace.exp ((-(Complex.I * z₀.im)) • H)) * hH.eigenvectorUnitary.val) i i *
              (Real.exp (-hH.eigenvalues i) : ℂ) := by
          simp only [expChain, Matrix.mul_one]
          rw [hsplit, ← Matrix.mul_assoc]
          have hexp : NormedSpace.exp (-H) =
              hH.eigenvectorUnitary.val *
                Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ)) *
                hH.eigenvectorUnitary.valᴴ := by
            simpa using exp_real_smul_hermitian hH (-1)
          rw [hexp, show B₀ * NormedSpace.exp ((-(Complex.I * z₀.im)) • H) *
                (hH.eigenvectorUnitary.val *
                  Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ)) *
                  hH.eigenvectorUnitary.valᴴ) =
              (B₀ * NormedSpace.exp ((-(Complex.I * z₀.im)) • H) *
                hH.eigenvectorUnitary.val *
                Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ))) *
                hH.eigenvectorUnitary.valᴴ by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm,
            show hH.eigenvectorUnitary.valᴴ *
                (B₀ * NormedSpace.exp ((-(Complex.I * z₀.im)) • H) *
                  hH.eigenvectorUnitary.val *
                  Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ))) =
              (hH.eigenvectorUnitary.valᴴ *
                (B₀ * NormedSpace.exp ((-(Complex.I * z₀.im)) • H)) *
                hH.eigenvectorUnitary.val) *
                Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ)) by
                simp [Matrix.mul_assoc]]
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [htr_eq]
        calc ‖∑ i : ι, _‖
            ≤ ∑ i : ι, ‖(hH.eigenvectorUnitary.valᴴ * (B₀ *
                NormedSpace.exp ((-(Complex.I * z₀.im)) • H)) *
                hH.eigenvectorUnitary.val) i i‖ * Real.exp (-hH.eigenvalues i) := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          _ ≤ ∑ i : ι, 1 * Real.exp (-hH.eigenvalues i) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (hB'.entry_norm_le i i) (Real.exp_pos _).le
          _ = Z := by simp [Z, trace_exp_neg_re hH]
      | cons p₁ rest' =>
        -- Inductive step: length n + 1 ≥ 2
        rcases p₁ with ⟨B₁, z₁⟩
        have hlen' : rest'.length + 1 = n := by simpa using hlen
        have hB₀ : OpNormLe B₀ 1 := hnorm (B₀, z₀) (by simp)
        have hB₁ : OpNormLe B₁ 1 := hnorm (B₁, z₁) (by simp)
        have ha : 0 ≤ z₀.re := hre (B₀, z₀) (by simp)
        have hb : 0 ≤ z₁.re := hre (B₁, z₁) (by simp)
        have hadd_exp : ∀ w₁ w₂ : ℂ,
            NormedSpace.exp (w₁ • H) * NormedSpace.exp (w₂ • H) =
              NormedSpace.exp ((w₁ + w₂) • H) := exp_add_smul_hermitian hH
        -- Absorb imaginary parts into B₀ and B₁
        let U₀ := NormedSpace.exp ((-(Complex.I * z₀.im)) • H)
        let U₁ := NormedSpace.exp ((-(Complex.I * z₁.im)) • H)
        have hU₀ : OpNormLe U₀ 1 := by
          simpa [U₀, neg_mul] using opNormLe_exp_imag_hermitian hH (-z₀.im)
        have hU₁ : OpNormLe U₁ 1 := by
          simpa [U₁, neg_mul] using opNormLe_exp_imag_hermitian hH (-z₁.im)
        let A₀ := B₀ * U₀
        let A₁ := B₁ * U₁
        have hA₀ : OpNormLe A₀ 1 := by simpa using hB₀.mul hU₀
        have hA₁ : OpNormLe A₁ 1 := by simpa using hB₁.mul hU₁
        have hz₀_eq : -z₀ = -(Complex.I * z₀.im) + -(z₀.re : ℂ) := by
          apply Complex.ext <;> simp
        have hz₁_eq : -z₁ = -(Complex.I * z₁.im) + -(z₁.re : ℂ) := by
          apply Complex.ext <;> simp
        have hchain_eq : expChain H ((B₀, z₀) :: (B₁, z₁) :: rest') =
            expChain H ((A₀, (z₀.re : ℂ)) :: (A₁, (z₁.re : ℂ)) :: rest') := by
          simp only [expChain, A₀, A₁, U₀, U₁]
          rw [hz₀_eq, hz₁_eq, ← hadd_exp, ← hadd_exp]
          simp [Matrix.mul_assoc]
        rw [hchain_eq]
        set s : ℝ := z₀.re + z₁.re
        by_cases hs : s = 0
        · have ha0 : z₀.re = 0 := by linarith
          have hb0 : z₁.re = 0 := by linarith
          have hmerge : expChain H ((A₀, (z₀.re : ℂ)) :: (A₁, (z₁.re : ℂ)) :: rest') =
              expChain H ((A₀ * A₁, 0) :: rest') := by
            simp [expChain, ha0, hb0, Matrix.mul_assoc]
          rw [hmerge]
          apply ih ((A₀ * A₁, 0) :: rest') (by simpa using hlen') (by simp)
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · simpa using hA₀.mul hA₁
            · exact hnorm p (by simp [hp])
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · simp
            · exact hre p (by simp [hp])
          · simp only [List.map_cons, List.sum_cons, Complex.zero_re] at hsum ⊢
            linarith
        · have hspos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hs)
          let g : ℂ → ℂ := fun w =>
            Matrix.trace (expChain H ((A₀, w * s) :: (A₁, (1 - w) * s) :: rest')) / (Z : ℂ)
          have hg_diff : Differentiable ℂ g := by
            have hdiff_exp : ∀ f : ℂ → ℂ, Differentiable ℂ f →
                ∀ i j : ι, Differentiable ℂ (fun w => NormedSpace.exp (f w • H) i j) := by
              intro f hf i j
              have heq : (fun w => NormedSpace.exp (f w • H) i j) = fun w =>
                  ∑ k : ι, hH.eigenvectorUnitary.val i k *
                    Complex.exp (f w * (hH.eigenvalues k : ℂ)) *
                    hH.eigenvectorUnitary.valᴴ k j := by
                ext w
                rw [exp_smul_hermitian hH (f w)]
                simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
              rw [heq]
              exact Differentiable.fun_sum fun k _ =>
                ((differentiable_const _).mul
                  (Complex.differentiable_exp.comp (hf.mul (differentiable_const _)))).mul
                  (differentiable_const _)
            have hdiff_mul : ∀ (f₁ f₂ : ℂ → Matrix ι ι ℂ),
                (∀ i j, Differentiable ℂ (fun w => f₁ w i j)) →
                (∀ i j, Differentiable ℂ (fun w => f₂ w i j)) →
                ∀ i j, Differentiable ℂ (fun w => (f₁ w * f₂ w) i j) := by
              intro f₁ f₂ h₁ h₂ i j
              simp only [Matrix.mul_apply]
              exact Differentiable.fun_sum fun k _ => (h₁ i k).mul (h₂ k j)
            have h1 := hdiff_mul (fun _ => A₀) (fun w => NormedSpace.exp ((-(w * s)) • H))
              (fun _ _ => differentiable_const _) (hdiff_exp _ (differentiable_id.mul (differentiable_const _) |>.neg))
            have h2 := hdiff_mul _ (fun _ => A₁) h1 (fun _ _ => differentiable_const _)
            have h3 := hdiff_mul _ (fun w => NormedSpace.exp ((-((1 - w) * s)) • H)) h2
              (hdiff_exp _ (((differentiable_const 1).sub differentiable_id).mul (differentiable_const _) |>.neg))
            have h4 := hdiff_mul _ (fun _ => expChain H rest') h3 (fun _ _ => differentiable_const _)
            have htr : Differentiable ℂ (fun w : ℂ => Matrix.trace
                (expChain H ((A₀, w * s) :: (A₁, (1 - w) * s) :: rest'))) := by
              have : (fun w : ℂ => Matrix.trace (expChain H ((A₀, w * s) :: (A₁, (1 - w) * s) :: rest'))) =
                  fun w : ℂ => ∑ i : ι, (A₀ * NormedSpace.exp ((-(w * s)) • H) * A₁ *
                    NormedSpace.exp ((-((1 - w) * s)) • H) * expChain H rest') i i := by
                ext w; simp [expChain, Matrix.trace, Matrix.diag, Matrix.mul_assoc]
              rw [this]
              exact Differentiable.fun_sum fun i _ => h4 i i
            exact htr.div_const (Z : ℂ)
          -- Boundedness on the strip 0 ≤ Re w ≤ 1
          have hM : ∃ M : ℝ, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → ‖g w‖ ≤ M := by
            obtain ⟨cR, hcR⟩ := OpNormLe.exists_bound (expChain H rest')
            let Λ : ℝ := ∑ i : ι, |hH.eigenvalues i|
            have hΛ : ∀ i : ι, |hH.eigenvalues i| ≤ Λ := fun i =>
              Finset.single_le_sum (f := fun k => |hH.eigenvalues k|)
                (fun k _ => abs_nonneg _) (Finset.mem_univ i)
            have hexp_norm : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ s →
                OpNormLe (NormedSpace.exp ((-z) • H)) (Real.exp (s * Λ)) := fun z hz0 hzs => by
              rw [exp_smul_hermitian hH (-z)]
              have hU : OpNormLe hH.eigenvectorUnitary.val 1 :=
                OpNormLe.of_unitary (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
              have hD : OpNormLe (Matrix.diagonal fun i =>
                  Complex.exp ((-z) * (hH.eigenvalues i : ℂ))) (Real.exp (s * Λ)) := by
                refine OpNormLe.of_diagonal (Real.exp_pos _).le fun i => ?_
                rw [Complex.norm_exp]
                apply Real.exp_le_exp.mpr
                have hre_eq : ((-z) * (hH.eigenvalues i : ℂ)).re = -z.re * hH.eigenvalues i := by
                  simp [Complex.mul_re]
                rw [hre_eq]
                calc -z.re * hH.eigenvalues i
                    ≤ z.re * |hH.eigenvalues i| := by
                      nlinarith [neg_abs_le (hH.eigenvalues i)]
                  _ ≤ s * Λ := mul_le_mul hzs (hΛ i) (abs_nonneg _) hspos.le
              simpa using (hU.mul hD).mul hU.conjTranspose
            refine ⟨(Fintype.card ι : ℝ) * (Real.exp (s * Λ) * Real.exp (s * Λ) * cR) / Z,
              fun w hw0 hw1 => ?_⟩
            have h1_op := hexp_norm (w * s) (by simp [Complex.mul_re]; nlinarith)
              (by simp [Complex.mul_re]; nlinarith)
            have h2_op := hexp_norm ((1 - w) * s) (by simp [Complex.mul_re]; nlinarith)
              (by simp [Complex.mul_re]; nlinarith)
            have hprod_op : OpNormLe (expChain H ((A₀, w * s) :: (A₁, (1 - w) * s) :: rest'))
                (Real.exp (s * Λ) * Real.exp (s * Λ) * cR) := by
              have : expChain H ((A₀, w * s) :: (A₁, (1 - w) * s) :: rest') =
                  A₀ * NormedSpace.exp ((-(w * s)) • H) * A₁ *
                    NormedSpace.exp ((-((1 - w) * s)) • H) * expChain H rest' := by
                simp [expChain, Matrix.mul_assoc]
              rw [this]
              simpa [mul_assoc] using (((hA₀.mul h1_op).mul hA₁).mul h2_op).mul hcR
            simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
            apply div_le_div_of_nonneg_right _ hZpos.le
            calc ‖Matrix.trace _‖
                ≤ ∑ i : ι, ‖expChain H ((A₀, w * s) :: (A₁, (1 - w) * s) :: rest') i i‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _i : ι, Real.exp (s * Λ) * Real.exp (s * Λ) * cR :=
                  Finset.sum_le_sum fun i _ => hprod_op.entry_norm_le i i
              _ = (Fintype.card ι : ℝ) * (Real.exp (s * Λ) * Real.exp (s * Λ) * cR) := by
                  simp
          obtain ⟨M, hM⟩ := hM
          -- Boundary Re w = 0
          have hg0 : ∀ y : ℝ, ‖g (Complex.I * y)‖ ≤ 1 := fun y => by
            let Uy := NormedSpace.exp ((-(Complex.I * (y * s))) • H)
            let Uyi := NormedSpace.exp ((Complex.I * ((y * s : ℝ) : ℂ)) • H)
            have hUy : OpNormLe Uy 1 := by
              simpa [Uy, neg_mul] using opNormLe_exp_imag_hermitian hH (-(y * s))
            have hUyi : OpNormLe Uyi 1 := opNormLe_exp_imag_hermitian hH (y * s)
            have heq : expChain H ((A₀, Complex.I * y * s) :: (A₁, (1 - Complex.I * y) * s) :: rest') =
                expChain H ((A₀ * Uy * A₁ * Uyi, (s : ℂ)) :: rest') := by
              simp only [expChain, Uy, Uyi]
              have h1 : -(Complex.I * (y : ℂ) * (s : ℂ)) = -(Complex.I * ((y * s : ℝ) : ℂ)) := by
                push_cast; ring
              have h2 : -((1 - Complex.I * (y : ℂ)) * (s : ℂ)) =
                  Complex.I * ((y * s : ℝ) : ℂ) + -(s : ℂ) := by
                push_cast; ring
              rw [h1, h2, ← hadd_exp]
              simp [Matrix.mul_assoc]
            simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
            rw [div_le_one hZpos, heq]
            apply ih ((A₀ * Uy * A₁ * Uyi, (s : ℂ)) :: rest') (by simpa using hlen') (by simp)
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · simpa using ((hA₀.mul hUy).mul hA₁).mul hUyi
              · exact hnorm p (by simp [hp])
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · simpa using hspos.le
              · exact hre p (by simp [hp])
            · simp only [List.map_cons, List.sum_cons, Complex.ofReal_re] at hsum ⊢
              linarith
          -- Boundary Re w = 1
          have hg1 : ∀ y : ℝ, ‖g (1 + Complex.I * y)‖ ≤ 1 := fun y => by
            let Uy := NormedSpace.exp ((-(Complex.I * (y * s))) • H)
            let Uyi := NormedSpace.exp ((Complex.I * ((y * s : ℝ) : ℂ)) • H)
            have hUy : OpNormLe Uy 1 := by
              simpa [Uy, neg_mul] using opNormLe_exp_imag_hermitian hH (-(y * s))
            have hUyi : OpNormLe Uyi 1 := opNormLe_exp_imag_hermitian hH (y * s)
            have heq : expChain H ((A₀, (1 + Complex.I * y) * s) ::
                  (A₁, (1 - (1 + Complex.I * y)) * s) :: rest') =
                A₀ * NormedSpace.exp ((-(s : ℂ)) • H) * (Uy * A₁ * Uyi) * expChain H rest' := by
              simp only [expChain, Uy, Uyi]
              have h1 : -((1 + Complex.I * (y : ℂ)) * (s : ℂ)) =
                  -(s : ℂ) + -(Complex.I * ((y * s : ℝ) : ℂ)) := by push_cast; ring
              have h2 : -((1 - (1 + Complex.I * (y : ℂ))) * (s : ℂ)) =
                  Complex.I * ((y * s : ℝ) : ℂ) := by push_cast; ring
              rw [h1, h2, ← hadd_exp]
              simp [Matrix.mul_assoc]
            simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
            rw [div_le_one hZpos, heq]
            cases rest' with
            | nil =>
              have hcyc : Matrix.trace (A₀ * NormedSpace.exp ((-(s : ℂ)) • H) *
                    (Uy * A₁ * Uyi) * expChain H []) =
                  Matrix.trace (expChain H [((Uy * A₁ * Uyi) * A₀, (s : ℂ))]) := by
                simp only [expChain, Matrix.mul_one]
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
              rw [hcyc]
              apply ih [((Uy * A₁ * Uyi) * A₀, (s : ℂ))] (by simpa using hlen') (by simp)
              · intro p hp; simp only [List.mem_singleton] at hp; subst hp
                simpa using ((hUy.mul hA₁).mul hUyi).mul hA₀
              · intro p hp; simp only [List.mem_singleton] at hp; subst hp
                simpa using hspos.le
              · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  Complex.ofReal_re, add_zero] at hsum ⊢
                linarith
            | cons p₂ rest'' =>
              rcases p₂ with ⟨B₂, z₂⟩
              have hmerge : A₀ * NormedSpace.exp ((-(s : ℂ)) • H) * (Uy * A₁ * Uyi) *
                    expChain H ((B₂, z₂) :: rest'') =
                  expChain H ((A₀, (s : ℂ)) :: (Uy * A₁ * Uyi * B₂, z₂) :: rest'') := by
                simp [expChain, Matrix.mul_assoc]
              rw [hmerge]
              apply ih ((A₀, (s : ℂ)) :: (Uy * A₁ * Uyi * B₂, z₂) :: rest'')
                (by simpa using hlen') (by simp)
              · intro p hp
                simp only [List.mem_cons] at hp
                rcases hp with rfl | rfl | hp
                · exact hA₀
                · simpa using ((hUy.mul hA₁).mul hUyi).mul (hnorm (B₂, z₂) (by simp))
                · exact hnorm p (by simp [hp])
              · intro p hp
                simp only [List.mem_cons] at hp
                rcases hp with rfl | rfl | hp
                · simpa using hspos.le
                · exact hre (B₂, z₂) (by simp)
                · exact hre p (by simp [hp])
              · simp only [List.map_cons, List.sum_cons, Complex.ofReal_re] at hsum ⊢
                linarith
          have hres := hadamard_three_lines hg_diff hM hg0 hg1
            (div_nonneg ha hspos.le) ((div_le_one hspos).mpr (by linarith))
          have hw_val : ((z₀.re / s : ℝ) : ℂ) * (s : ℂ) = (z₀.re : ℂ) ∧
              (1 - ((z₀.re / s : ℝ) : ℂ)) * (s : ℂ) = (z₁.re : ℂ) := by
            constructor
            · norm_cast; exact div_mul_cancel₀ z₀.re hspos.ne'
            · norm_cast; field_simp [hspos.ne']; linarith
          simp only [g, hw_val.1, hw_val.2, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hZpos.le] at hres
          rwa [div_le_one hZpos] at hres

/-- Generalized Schatten–Hölder trace inequality for a single Hermitian matrix `H`. -/
lemma norm_trace_expChain_le [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ls : List (Matrix ι ι ℂ × ℝ × ℝ)) (hne : ls ≠ [])
    (hnorm : ∀ p ∈ ls, OpNormLe p.1 p.2.2)
    (hΔ : ∀ p ∈ ls, 0 ≤ p.2.1)
    (hsum : (ls.map (fun p => p.2.1)).sum = 1) :
    ‖Matrix.trace (expChain H (ls.map fun p => (p.1, (p.2.1 : ℂ))))‖ ≤
      (ls.map (fun p => p.2.2)).prod * (Matrix.trace (NormedSpace.exp (-H))).re := by
  by_cases hzero : ∃ p ∈ ls, p.2.2 = 0
  · obtain ⟨p, hp, hp0⟩ := hzero
    have hprod0 : (ls.map (fun q => q.2.2)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, hp0⟩)
    have hA0 : p.1 = 0 := (hp0 ▸ hnorm p hp).eq_zero_of_zero
    have hchain0 : expChain H (ls.map fun q => (q.1, (q.2.1 : ℂ))) = 0 := by
      have hmem : (p.1, (p.2.1 : ℂ)) ∈ ls.map (fun q => (q.1, (q.2.1 : ℂ))) :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
      rw [hl, expChain_append]
      simp [expChain, hA0]
    rw [hchain0, hprod0, Matrix.trace_zero, norm_zero, zero_mul]
  · push_neg at hzero
    have hpos : ∀ p ∈ ls, 0 < p.2.2 := fun p hp =>
      lt_of_le_of_ne (hnorm p hp).1 (Ne.symm (hzero p hp))
    set P : ℝ := (ls.map (fun q => q.2.2)).prod
    have hPpos : 0 < P := List.prod_pos fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hpos p hp
    let scaled := ls.map fun p => (((p.2.2)⁻¹ : ℂ) • p.1, (p.2.1 : ℂ))
    have hscaled_gen : ∀ (ms : List (Matrix ι ι ℂ × ℝ × ℝ)),
        expChain H (ms.map fun p => (((p.2.2)⁻¹ : ℂ) • p.1, (p.2.1 : ℂ))) =
          (((ms.map fun q => q.2.2).prod⁻¹ : ℝ) : ℂ) • expChain H (ms.map fun p => (p.1, (p.2.1 : ℂ))) := by
      intro ms; induction ms with
      | nil => simp [expChain]
      | cons p rest ih =>
        simp only [List.map_cons, List.prod_cons, expChain, Matrix.smul_mul, Matrix.mul_smul]
        rw [ih, Matrix.mul_smul, smul_smul]
        exact congrArg (· • _) (by simp only [Complex.ofReal_mul, Complex.ofReal_inv, mul_inv_rev]; ring)
    have hscaled : expChain H scaled = ((P⁻¹ : ℂ) • expChain H (ls.map fun p => (p.1, (p.2.1 : ℂ)))) :=
      by simpa [scaled, P, Complex.ofReal_inv] using hscaled_gen ls
    have hbound := trace_expChain_le_one_aux hH scaled.length scaled rfl
      (by simp [scaled, hne])
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have h := (hnorm p hp).smul ((p.2.2 : ℂ)⁻¹)
        simpa [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos p hp).le,
          inv_mul_cancel₀ (hpos p hp).ne'] using h)
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        simpa using hΔ p hp)
      (by simpa [scaled, List.map_map, Function.comp_def] using hsum)
    rw [hscaled, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hPpos.le] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound hPpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hPpos.ne', one_mul] at hmul
    exact hmul

end Spectral

/-! ## Section 3: Duhamel Formula, Time-Ordered Products, and Iterated Integrals -/

section Duhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma continuous_exp_matrix (H : Matrix ι ι ℂ) :
    Continuous (fun t : ℝ => NormedSpace.exp (t • H)) := by
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

lemma hasDerivAt_exp_line (A B : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => NormedSpace.exp (A + x • B))
      (∫ u in (0 : ℝ)..1,
        NormedSpace.exp (u • (A + s • B)) * B * NormedSpace.exp ((1 - u) • (A + s • B))) s := by
  set X : Matrix ι ι ℂ := A + s • B
  have hdiff_quot : ∀ h : ℝ,
      NormedSpace.exp (A + (s + h) • B) - NormedSpace.exp (A + s • B) =
        h • ∫ t in (0 : ℝ)..1,
          NormedSpace.exp ((1 - t) • X) * B * NormedSpace.exp (t • (X + h • B)) := by
    intro h
    let φ : ℝ → Matrix ι ι ℂ := fun t =>
      NormedSpace.exp ((1 - t) • X) * NormedSpace.exp (t • (X + h • B))
    have hφ : ∀ t : ℝ, HasDerivAt φ
        (h • (NormedSpace.exp ((1 - t) • X) * B * NormedSpace.exp (t • (X + h • B)))) t := by
      intro t
      have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((1 - r) • X))
          (NormedSpace.exp ((1 - t) • X) * (-X)) t := by
        have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) |>.congr_deriv (by ring)
        have hb : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • X))
            (NormedSpace.exp ((1 - t) • X) * X) (1 - t) :=
          hasDerivAt_exp_smul_const X (1 - t)
        exact (HasDerivAt.scomp t hb ha).congr_deriv (by simp [Matrix.mul_neg])
      have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (X + h • B)))
          ((X + h • B) * NormedSpace.exp (t • (X + h • B))) t :=
        hasDerivAt_exp_smul_const' (X + h • B) t
      convert h1.mul h2 using 1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      module
    have hcont : Continuous (fun t : ℝ =>
        h • (NormedSpace.exp ((1 - t) • X) * B * NormedSpace.exp (t • (X + h • B)))) := by
      refine (Continuous.mul (Continuous.mul ?_ continuous_const) ?_).const_smul h
      · exact NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
      · exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ t)
      (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul] at hftc
    have h0 : φ 0 = NormedSpace.exp X := by simp [φ]
    have h1 : φ 1 = NormedSpace.exp (X + h • B) := by simp [φ]
    have heqX : A + (s + h) • B = X + h • B := by simp [X, add_smul, add_assoc]
    rw [heqX]
    change NormedSpace.exp (X + h • B) - NormedSpace.exp X = _
    rw [← h1, ← h0]; exact hftc.symm
  have hcov : (∫ u in (0 : ℝ)..1, NormedSpace.exp (u • X) * B * NormedSpace.exp ((1 - u) • X)) =
      ∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • X) * B * NormedSpace.exp (t • X) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun u => NormedSpace.exp (u • X) * B * NormedSpace.exp ((1 - u) • X)) (1 : ℝ) (a := 0) (b := 1)
    simpa using this.symm
  rw [hcov, hasDerivAt_iff_tendsto_slope_zero]
  have hsl : (fun h : ℝ => h⁻¹ • (NormedSpace.exp (A + (s + h) • B) - NormedSpace.exp (A + s • B))) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
      fun h => ∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • X) * B * NormedSpace.exp (t • (X + h • B)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hdiff_quot h, smul_smul, inv_mul_cancel₀ (Set.mem_compl_singleton_iff.mp hh), one_smul]
  refine Filter.Tendsto.congr' hsl.symm ?_
  have hcont_joint : Continuous (fun p : ℝ × ℝ =>
      NormedSpace.exp ((1 - p.2) • X) * B * NormedSpace.exp (p.2 • (X + p.1 • B))) :=
    ((NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_snd).smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp
        (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const))))
  have hcont_int : Continuous (fun h : ℝ => ∫ t in (0 : ℝ)..1,
      NormedSpace.exp ((1 - t) • X) * B * NormedSpace.exp (t • (X + h • B))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_joint 0 1
  simpa using (hcont_int.tendsto 0).mono_left nhdsWithin_le_nhds

lemma hasDerivAt_exp_neg_beta (β : ℝ) (H D : Matrix ι ι ℂ) (Δ s : ℝ) :
    HasDerivAt (fun x : ℝ => NormedSpace.exp ((-Δ * β) • (H + x • D)))
      ((-β) • ∫ τ in (0 : ℝ)..Δ,
        NormedSpace.exp ((-τ * β) • (H + s • D)) * D *
          NormedSpace.exp ((-(Δ - τ) * β) • (H + s • D))) s := by
  have h1 : (fun x : ℝ => NormedSpace.exp ((-Δ * β) • (H + x • D))) =
      fun x : ℝ => NormedSpace.exp ((-Δ * β) • H + x • ((-Δ * β) • D)) := by
    ext x; congr 1; simp [smul_add, smul_smul, mul_comm]
  rw [h1]
  convert hasDerivAt_exp_line ((-Δ * β) • H) ((-Δ * β) • D) s using 1
  have harg : (-Δ * β) • H + s • ((-Δ * β) • D) = (-Δ * β) • (H + s • D) := by
    simp [smul_add, smul_smul, mul_comm]
  rw [harg]
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  · have hpull : (∫ u in (0 : ℝ)..1,
        NormedSpace.exp (u • ((-Δ * β) • (H + s • D))) * ((-Δ * β) • D) *
          NormedSpace.exp ((1 - u) • ((-Δ * β) • (H + s • D)))) =
        (-Δ * β) • ∫ u in (0 : ℝ)..1,
          NormedSpace.exp ((-(u * Δ) * β) • (H + s • D)) * D *
            NormedSpace.exp ((-(Δ - u * Δ) * β) • (H + s • D)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 2 <;> congr 1 <;> ring
    rw [hpull]
    have hcov := intervalIntegral.integral_comp_mul_right
      (fun τ => NormedSpace.exp ((-τ * β) • (H + s • D)) * D *
        NormedSpace.exp ((-(Δ - τ) * β) • (H + s • D))) hΔ (a := 0) (b := 1)
    simp only [zero_mul, one_mul] at hcov
    rw [show (-Δ * β) = (-β) * Δ by ring, mul_smul]
    congr 1
    rw [eq_comm] at hcov
    have := congrArg (Δ • ·) hcov
    simp only [smul_smul, mul_inv_cancel₀ hΔ, one_smul] at this
    exact this

/-- Sorted time-ordered product from time `lo` to `1` with operator insertions. -/
noncomputable def toAux (β : ℝ) (H : Matrix ι ι ℂ) : ℝ → List (ℝ × ℝ × Matrix ι ι ℂ) → Matrix ι ι ℂ
  | lo, [] => NormedSpace.exp ((-(1 - lo) * β) • H)
  | lo, (t, _, B) :: rest => NormedSpace.exp ((-(t - lo) * β) • H) * B * toAux β H t rest

/-- Prefix of `toAux` (without the trailing exponential). -/
noncomputable def toPre (β : ℝ) (H : Matrix ι ι ℂ) : ℝ → List (ℝ × ℝ × Matrix ι ι ℂ) → Matrix ι ι ℂ
  | _, [] => 1
  | lo, (t, _, B) :: rest => NormedSpace.exp ((-(t - lo) * β) • H) * B * toPre β H t rest

def lastTime (lo : ℝ) : List (ℝ × ℝ × Matrix ι ι ℂ) → ℝ
  | [] => lo
  | (t, _, _) :: rest => lastTime t rest

lemma toAux_append (β : ℝ) (H : Matrix ι ι ℂ) :
    ∀ (pre suf : List (ℝ × ℝ × Matrix ι ι ℂ)) (lo : ℝ),
      toAux β H lo (pre ++ suf) = toPre β H lo pre * toAux β H (lastTime lo pre) suf
  | [], _, _ => by simp [toPre, lastTime]
  | (t, _, B) :: rest, suf, lo => by
      simp [toPre, toAux, lastTime, toAux_append β H rest suf t, Matrix.mul_assoc]

lemma toPre_append_singleton (β : ℝ) (H : Matrix ι ι ℂ) :
    ∀ (pre : List (ℝ × ℝ × Matrix ι ι ℂ)) (lo t c : ℝ) (B : Matrix ι ι ℂ),
      toPre β H lo (pre ++ [(t, c, B)]) =
        toPre β H lo pre * (NormedSpace.exp ((-(t - lastTime lo pre) * β) • H) * B)
  | [], _, _, _, _ => by simp [toPre, lastTime]
  | (tp, _, Bp) :: rest, lo, t, c, B => by
      simp [toPre, lastTime, toPre_append_singleton β H rest tp t c B, Matrix.mul_assoc]

lemma lastTime_append_singleton (lo : ℝ) :
    ∀ (pre : List (ℝ × ℝ × Matrix ι ι ℂ)) (t c : ℝ) (B : Matrix ι ι ℂ),
      lastTime lo (pre ++ [(t, c, B)]) = t
  | [], _, _, _ => rfl
  | (tp, _, _) :: rest, t, c, B => lastTime_append_singleton tp rest t c B

/-- Duhamel derivative of `toAux` (without the leading `-β` factor). -/
noncomputable def duhamelAux (β : ℝ) (H D : Matrix ι ι ℂ) :
    ℝ → List (ℝ × ℝ × Matrix ι ι ℂ) → Matrix ι ι ℂ
  | lo, [] =>
      ∫ τ in lo..1, NormedSpace.exp ((-(τ - lo) * β) • H) * D *
        NormedSpace.exp ((-(1 - τ) * β) • H)
  | lo, (t, _, B) :: rest =>
      (∫ τ in lo..t, NormedSpace.exp ((-(τ - lo) * β) • H) * D *
        NormedSpace.exp ((-(t - τ) * β) • H) * B * toAux β H t rest) +
      NormedSpace.exp ((-(t - lo) * β) • H) * B * duhamelAux β H D t rest

lemma continuous_exp_smul_const (c : ℝ) {α : Type*} [TopologicalSpace α]
    {H : α → Matrix ι ι ℂ} (hH : Continuous H) :
    Continuous (fun a => NormedSpace.exp (c • H a)) :=
  NormedSpace.exp_continuous.comp (hH.const_smul c)

lemma continuous_toAux (β : ℝ) {α : Type*} [TopologicalSpace α]
    (H : α → Matrix ι ι ℂ) (hH : Continuous H) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      Continuous (fun a => toAux β (H a) lo ins)
  | lo, [] => continuous_exp_smul_const (-(1 - lo) * β) hH
  | lo, (t, _, B) :: rest =>
      ((continuous_exp_smul_const (-(t - lo) * β) hH).mul continuous_const).mul
        (continuous_toAux β H hH t rest)

lemma continuous_toPre (β : ℝ) {α : Type*} [TopologicalSpace α]
    (H : α → Matrix ι ι ℂ) (hH : Continuous H) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      Continuous (fun a => toPre β (H a) lo ins)
  | _, [] => continuous_const
  | lo, (t, _, _) :: rest =>
      ((continuous_exp_smul_const (-(t - lo) * β) hH).mul continuous_const).mul
        (continuous_toPre β H hH t rest)

lemma continuous_exp_smul_fun {α : Type*} [TopologicalSpace α]
    {c : α → ℝ} {H : α → Matrix ι ι ℂ} (hc : Continuous c) (hH : Continuous H) :
    Continuous (fun a => NormedSpace.exp (c a • H a)) :=
  NormedSpace.exp_continuous.comp (hc.smul hH)

lemma continuous_duhamelAux (β : ℝ) {α : Type*} [TopologicalSpace α]
    (H : α → Matrix ι ι ℂ) (hH : Continuous H) (D : Matrix ι ι ℂ) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      Continuous (fun a => duhamelAux β (H a) D lo ins)
  | lo, [] => by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun a τ => NormedSpace.exp ((-(τ - lo) * β) • H a) * D *
          NormedSpace.exp ((-(1 - τ) * β) • H a)) ?_ lo 1
      exact ((continuous_exp_smul_fun
          (((continuous_snd.sub continuous_const).neg).mul continuous_const)
          (hH.comp continuous_fst)).mul continuous_const).mul
        (continuous_exp_smul_fun
          (((continuous_const.sub continuous_snd).neg).mul continuous_const)
          (hH.comp continuous_fst))
  | lo, (t, _, B) :: rest => by
      refine Continuous.add ?_ ?_
      · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun a τ => NormedSpace.exp ((-(τ - lo) * β) • H a) * D *
            NormedSpace.exp ((-(t - τ) * β) • H a) * B * toAux β (H a) t rest) ?_ lo t
        exact ((((continuous_exp_smul_fun
            (((continuous_snd.sub continuous_const).neg).mul continuous_const)
            (hH.comp continuous_fst)).mul continuous_const).mul
          (continuous_exp_smul_fun
            (((continuous_const.sub continuous_snd).neg).mul continuous_const)
            (hH.comp continuous_fst))).mul continuous_const).mul
          ((continuous_toAux β H hH t rest).comp continuous_fst)
      · exact ((continuous_exp_smul_const (-(t - lo) * β) hH).mul continuous_const).mul
          (continuous_duhamelAux β H hH D t rest)

lemma hasDerivAt_toAux (β : ℝ) (H D : Matrix ι ι ℂ) (s : ℝ) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      HasDerivAt (fun x : ℝ => toAux β (H + x • D) lo ins)
        ((-β) • duhamelAux β (H + s • D) D lo ins) s
  | lo, [] => by
      have h := hasDerivAt_exp_neg_beta β H D (1 - lo) s
      have hcov := intervalIntegral.integral_comp_sub_right
        (fun τ => NormedSpace.exp ((-τ * β) • (H + s • D)) * D *
          NormedSpace.exp ((-(1 - lo - τ) * β) • (H + s • D))) lo (a := lo) (b := 1)
      simp only [sub_self] at hcov
      have hfeq : (fun x : ℝ => toAux β (H + x • D) lo []) =
          fun x : ℝ => NormedSpace.exp ((-(1 - lo) * β) • (H + x • D)) := rfl
      rw [hfeq]; convert h using 1
      refine congrArg (fun M : Matrix ι ι ℂ => (-β) • M) ?_
      rw [← hcov]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      rw [show 1 - lo - (τ - lo) = 1 - τ by ring]
  | lo, (t, c, B) :: rest => by
      have h1 := hasDerivAt_exp_neg_beta β H D (t - lo) s
      have h2 := hasDerivAt_toAux β H D s t rest
      have hmul := (h1.mul_const B).mul h2
      refine hmul.congr_deriv ?_
      have hcov := intervalIntegral.integral_comp_sub_right
        (fun τ => NormedSpace.exp ((-τ * β) • (H + s • D)) * D *
          NormedSpace.exp ((-(t - lo - τ) * β) • (H + s • D))) lo (a := lo) (b := t)
      simp only [sub_self] at hcov
      have hcont_f : Continuous (fun τ : ℝ =>
          NormedSpace.exp ((-(τ - lo) * β) • (H + s • D)) * D *
            NormedSpace.exp ((-(t - lo - (τ - lo)) * β) • (H + s • D))) :=
        ((NormedSpace.exp_continuous.comp
          (((continuous_id.sub continuous_const).neg.mul continuous_const).smul
            continuous_const)).mul continuous_const).mul
          (NormedSpace.exp_continuous.comp
            (((continuous_const.sub (continuous_id.sub continuous_const)).neg.mul continuous_const).smul
              continuous_const))
      have hpull : (∫ τ in lo..t,
          NormedSpace.exp ((-(τ - lo) * β) • (H + s • D)) * D *
            NormedSpace.exp ((-(t - τ) * β) • (H + s • D)) * B *
            toAux β (H + s • D) t rest) =
          (∫ τ in (0 : ℝ)..t - lo,
            NormedSpace.exp ((-τ * β) • (H + s • D)) * D *
              NormedSpace.exp ((-(t - lo - τ) * β) • (H + s • D))) * B *
            toAux β (H + s • D) t rest := by
        rw [← hcov]
        have hr1 : ∀ (R : Matrix ι ι ℂ) (g : ℝ → Matrix ι ι ℂ),
            IntervalIntegrable g MeasureTheory.volume lo t →
            (∫ τ in lo..t, g τ) * R = ∫ τ in lo..t, g τ * R := fun R g hg =>
          let lm : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
            LinearMap.toContinuousLinearMap
              { toFun := fun X => X * R
                map_add' := fun X Y => Matrix.add_mul X Y R
                map_smul' := fun r X => by simp [Matrix.smul_mul] }
          (lm.intervalIntegral_comp_comm hg).symm
        rw [hr1 B (fun τ => NormedSpace.exp ((-(τ - lo) * β) • (H + s • D)) * D *
              NormedSpace.exp ((-(t - lo - (τ - lo)) * β) • (H + s • D))) (hcont_f.intervalIntegrable lo t),
            hr1 (toAux β (H + s • D) t rest) (fun τ => NormedSpace.exp ((-(τ - lo) * β) • (H + s • D)) * D *
              NormedSpace.exp ((-(t - lo - (τ - lo)) * β) • (H + s • D)) * B) ((hcont_f.mul continuous_const).intervalIntegrable lo t)]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [show t - lo - (τ - lo) = t - τ by ring]
      dsimp only [duhamelAux]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← hpull, ← smul_add]

lemma toAux_ftc (β : ℝ) (H D : Matrix ι ι ℂ) (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)) :
    toAux β (H + D) lo ins - toAux β H lo ins =
      (-β) • ∫ s in (0 : ℝ)..1, duhamelAux β (H + s • D) D lo ins := by
  have hcont : Continuous (fun s : ℝ => (-β) • duhamelAux β (H + s • D) D lo ins) :=
    (continuous_duhamelAux β (fun s => H + s • D)
      (continuous_const.add (continuous_id.smul continuous_const)) D lo ins).const_smul (-β)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_toAux β H D s lo ins) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hftc
  simpa using hftc.symm

lemma duhamelAux_sum {α : Type*} (S : Finset α) (f : α → Matrix ι ι ℂ)
    (β : ℝ) (H : Matrix ι ι ℂ) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      duhamelAux β H (∑ a ∈ S, f a) lo ins =
        ∑ a ∈ S, duhamelAux β H (f a) lo ins
  | lo, [] => by
      simp only [duhamelAux]
      have hcongr : (fun τ => NormedSpace.exp ((-(τ - lo) * β) • H) * (∑ a ∈ S, f a) *
          NormedSpace.exp ((-(1 - τ) * β) • H)) =
          fun τ => ∑ a ∈ S, NormedSpace.exp ((-(τ - lo) * β) • H) * f a *
            NormedSpace.exp ((-(1 - τ) * β) • H) := by
        ext τ; simp [Matrix.mul_sum, Matrix.sum_mul]
      rw [hcongr]
      refine intervalIntegral.integral_finsetSum fun a _ => ?_
      exact (((NormedSpace.exp_continuous.comp
        (((continuous_id.sub continuous_const).neg.mul continuous_const).smul
          continuous_const)).mul continuous_const).mul
        (NormedSpace.exp_continuous.comp
          (((continuous_const.sub continuous_id).neg.mul continuous_const).smul
            continuous_const))).intervalIntegrable lo 1
  | lo, (t, _, B) :: rest => by
      simp only [duhamelAux]
      have hcongr : (fun τ => NormedSpace.exp ((-(τ - lo) * β) • H) * (∑ a ∈ S, f a) *
          NormedSpace.exp ((-(t - τ) * β) • H) * B * toAux β H t rest) =
          fun τ => ∑ a ∈ S, NormedSpace.exp ((-(τ - lo) * β) • H) * f a *
            NormedSpace.exp ((-(t - τ) * β) • H) * B * toAux β H t rest := by
        ext τ; simp [Matrix.mul_sum, Matrix.sum_mul]
      rw [hcongr, duhamelAux_sum S f β H t rest, Matrix.mul_sum, Finset.sum_add_distrib]
      congr 1
      refine intervalIntegral.integral_finsetSum fun a _ => ?_
      exact (((((NormedSpace.exp_continuous.comp
        (((continuous_id.sub continuous_const).neg.mul continuous_const).smul
          continuous_const)).mul continuous_const).mul
        (NormedSpace.exp_continuous.comp
          (((continuous_const.sub continuous_id).neg.mul continuous_const).smul
            continuous_const))).mul continuous_const).mul continuous_const).intervalIntegrable lo t

lemma duhamelAux_smul (β : ℝ) (H D : Matrix ι ι ℂ) (r : ℝ) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      duhamelAux β H (r • D) lo ins = r • duhamelAux β H D lo ins
  | lo, [] => by
      simp only [duhamelAux]
      have : (fun τ => NormedSpace.exp ((-(τ - lo) * β) • H) * (r • D) *
          NormedSpace.exp ((-(1 - τ) * β) • H)) =
          fun τ => r • (NormedSpace.exp ((-(τ - lo) * β) • H) * D *
            NormedSpace.exp ((-(1 - τ) * β) • H)) := by
        ext τ; simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [this, intervalIntegral.integral_smul]
  | lo, (t, _, B) :: rest => by
      simp only [duhamelAux]
      have : (fun τ => NormedSpace.exp ((-(τ - lo) * β) • H) * (r • D) *
          NormedSpace.exp ((-(t - τ) * β) • H) * B * toAux β H t rest) =
          fun τ => r • (NormedSpace.exp ((-(τ - lo) * β) • H) * D *
            NormedSpace.exp ((-(t - τ) * β) • H) * B * toAux β H t rest) := by
        ext τ; simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [this, intervalIntegral.integral_smul, duhamelAux_smul β H D r t rest,
        Matrix.mul_smul, smul_add]

lemma commute_exp_smul {Q H : Matrix ι ι ℂ} (h : Commute Q H) (c : ℝ) :
    Commute Q (NormedSpace.exp (c • H)) := by
  exact Commute.exp_right (by
    change Q * (c • H) = (c • H) * Q
    rw [Matrix.mul_smul, Matrix.smul_mul, h.eq])

lemma commute_toAux {Q H : Matrix ι ι ℂ} (β : ℝ) (hH : Commute Q H) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      (∀ p ∈ ins, Commute Q p.2.2) → Commute Q (toAux β H lo ins)
  | _, [], _ => commute_exp_smul hH _
  | lo, (t, c, B) :: rest, hins => by
      simp only [toAux]
      have h1 : Commute Q (NormedSpace.exp ((-(t - lo) * β) • H)) := commute_exp_smul hH _
      have h2 : Commute Q B := hins (t, c, B) (by simp)
      have h3 : Commute Q (toAux β H t rest) := commute_toAux β hH t rest fun p hp => hins p (by simp [hp])
      exact (h1.mul_right h2).mul_right h3

lemma trace_eq_zero_of_charge_shift {Q A X : Matrix ι ι ℂ} {q : ℂ}
    (hq : q ≠ 0) (hA : Q * A - A * Q = q • A) (hX : Commute Q X) :
    Matrix.trace (A * X) = 0 := by
  have h1 : q • Matrix.trace (A * X) = 0 := by
    rw [← Matrix.trace_smul, ← Matrix.smul_mul, ← hA, sub_mul, Matrix.trace_sub]
    rw [show A * Q * X = A * (Q * X) by rw [Matrix.mul_assoc], hX.eq,
      ← Matrix.mul_assoc, show Q * A * X = Q * (A * X) by rw [Matrix.mul_assoc],
      Matrix.trace_mul_comm Q (A * X), sub_self]
  exact (smul_eq_zero.mp h1).resolve_left hq

def InsSorted : ℝ → List (ℝ × ℝ × Matrix ι ι ℂ) → Prop
  | lo, [] => lo ≤ 1
  | lo, (t, _, _) :: rest => lo ≤ t ∧ InsSorted t rest

def InsNormLe (ins : List (ℝ × ℝ × Matrix ι ι ℂ)) : Prop :=
  ∀ p ∈ ins, OpNormLe p.2.2 p.2.1

def insNormProd (ins : List (ℝ × ℝ × Matrix ι ι ℂ)) : ℝ :=
  (ins.map fun p => p.2.1).prod

lemma insNormProd_nonneg {ins : List (ℝ × ℝ × Matrix ι ι ℂ)} (h : InsNormLe ins) :
    0 ≤ insNormProd ins :=
  List.prod_nonneg fun _ hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (h p hp).1

/-- Convert `toAux` to `expChain`, tracking operator-norm bounds. -/
def toChain (A : Matrix ι ι ℂ) (cA : ℝ) : ℝ → List (ℝ × ℝ × Matrix ι ι ℂ) →
    List (Matrix ι ι ℂ × ℝ × ℝ)
  | lo, [] => [(A, 1 - lo, cA)]
  | lo, (t, c, B) :: rest => (A, t - lo, cA) :: toChain B c t rest

lemma toAux_eq_expChain (β : ℝ) (H A : Matrix ι ι ℂ) (cA : ℝ) :
    ∀ (lo : ℝ) (ins : List (ℝ × ℝ × Matrix ι ι ℂ)),
      A * toAux β H lo ins =
        expChain (β • H) ((toChain A cA lo ins).map fun p => (p.1, (p.2.1 : ℂ)))
  | lo, [] => by
      simp only [toAux, toChain, List.map_cons, List.map_nil, expChain, Matrix.mul_one]
      congr 2; ext i j; simp [Complex.real_smul]; ring
  | lo, (t, c, B) :: rest => by
      simp only [toAux, toChain, List.map_cons, expChain, toAux_eq_expChain β H B c t rest,
        Matrix.mul_assoc]
      congr 2; congr 1; ext i j; simp [Complex.real_smul]; ring

lemma norm_trace_toAux_le [Nonempty ι] {β : ℝ} (_hβ : 0 < β) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {A : Matrix ι ι ℂ} {cA : ℝ} (hA : OpNormLe A cA)
    {ins : List (ℝ × ℝ × Matrix ι ι ℂ)}
    (hs : InsSorted 0 ins) (hn : InsNormLe ins) :
    ‖Matrix.trace (A * toAux β H 0 ins)‖ ≤
      cA * insNormProd ins * (Matrix.trace (NormedSpace.exp ((-β) • H))).re := by
  have hchain_ne : toChain A cA 0 ins ≠ [] := by cases ins <;> simp [toChain]
  have hchain_Δ : ∀ {X : Matrix ι ι ℂ} {cX l : ℝ} {is : List (ℝ × ℝ × Matrix ι ι ℂ)},
      InsSorted l is → ∀ p ∈ toChain X cX l is, 0 ≤ p.2.1 := by
    intro X cX l is
    induction is generalizing X cX l with
    | nil => intro h p hp; simp [toChain] at hp; subst hp; change 0 ≤ 1 - l; have : l ≤ 1 := h; linarith
    | cons q rest ih =>
      rcases q with ⟨t, c, B⟩
      intro h p hp
      simp only [toChain, List.mem_cons] at hp
      rcases hp with rfl | hp
      · change 0 ≤ t - l; linarith [h.1]
      · exact ih h.2 p hp
  have hchain_sum : ∀ {X : Matrix ι ι ℂ} {cX l : ℝ} {is : List (ℝ × ℝ × Matrix ι ι ℂ)},
      ((toChain X cX l is).map fun p => p.2.1).sum = 1 - l := by
    intro X cX l is
    induction is generalizing X cX l with
    | nil => simp [toChain]
    | cons q rest ih =>
      rcases q with ⟨t, c, B⟩
      simp only [toChain, List.map_cons, List.sum_cons, ih]; ring
  have hchain_norm : ∀ {X : Matrix ι ι ℂ} {cX l : ℝ} {is : List (ℝ × ℝ × Matrix ι ι ℂ)},
      OpNormLe X cX → InsNormLe is → ∀ p ∈ toChain X cX l is, OpNormLe p.1 p.2.2 := by
    intro X cX l is
    induction is generalizing X cX l with
    | nil =>
      intro hX _ p hp; simp [toChain] at hp; subst hp; exact hX
    | cons q rest ih =>
      rcases q with ⟨t, c, B⟩
      intro hX his p hp
      simp only [toChain, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hX
      · exact ih (his (t, c, B) (by simp)) (fun r hr => his r (by simp [hr])) p hp
  have hchain_prod : ∀ {X : Matrix ι ι ℂ} {cX l : ℝ} {is : List (ℝ × ℝ × Matrix ι ι ℂ)},
      ((toChain X cX l is).map fun p => p.2.2).prod = cX * insNormProd is := by
    intro X cX l is
    induction is generalizing X cX l with
    | nil => simp [toChain, insNormProd]
    | cons q rest ih =>
      rcases q with ⟨t, c, B⟩
      simp only [toChain, List.map_cons, List.prod_cons, ih, insNormProd]
  have hH' : (β • H).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, show star β = β from rfl, hH.eq]
  rw [toAux_eq_expChain β H A cA 0 ins]
  have hsum0 : ((toChain A cA 0 ins).map fun p => p.2.1).sum = 1 := by
    rw [hchain_sum]; ring
  have hres := norm_trace_expChain_le hH' (toChain A cA 0 ins) hchain_ne
    (hchain_norm hA hn) (hchain_Δ hs) hsum0
  have hneg : -(β • H) = (-β) • H := by simp [neg_smul]
  rw [hneg, hchain_prod] at hres
  exact hres

lemma continuous_snoc (k : ℕ) :
    Continuous (fun p : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) :=
  continuous_pi fun i =>
    Fin.lastCases (motive := fun j => Continuous fun p : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 j)
      (by simpa using continuous_snd)
      (fun j => by simpa [Function.comp_def, Fin.snoc_castSucc] using (continuous_apply j).comp continuous_fst)
      i

/-- Iterated integral over `[0, 1]^k`. -/
noncomputable def iterInt : ∀ (k : ℕ), ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => iterInt k fun s => ∫ u in (0 : ℝ)..1, f (Fin.snoc s u)

lemma iterInt_nonneg : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ},
    (∀ s, (∀ i, 0 ≤ s i ∧ s i ≤ 1) → 0 ≤ f s) → 0 ≤ iterInt k f
  | 0, f, hf => hf Fin.elim0 fun i => Fin.elim0 i
  | k + 1, f, hf =>
      iterInt_nonneg k fun s hs =>
        intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
          hf (Fin.snoc s u) fun i =>
            Fin.lastCases (motive := fun j => 0 ≤ Fin.snoc (α := fun _ => ℝ) s u j ∧ Fin.snoc (α := fun _ => ℝ) s u j ≤ 1)
              (by simpa using hu)
              (fun j => by simpa [Fin.snoc_castSucc] using hs j)
              i

lemma continuous_iterInt_param : ∀ (k : ℕ) {α : Type*} [TopologicalSpace α]
    {f : α → (Fin k → ℝ) → ℝ},
    Continuous (fun p : α × (Fin k → ℝ) => f p.1 p.2) →
    Continuous (fun a : α => iterInt k (f a))
  | 0, _, _, f, hf => hf.comp (continuous_id.prodMk continuous_const)
  | k + 1, α, _, f, hf => by
      refine continuous_iterInt_param k (f := fun a s => ∫ u in (0 : ℝ)..1, f a (Fin.snoc s u)) ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      exact hf.comp (continuous_fst.fst.prodMk ((continuous_snoc k).comp (continuous_fst.snd.prodMk continuous_snd)))

lemma iterInt_mono : ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ},
    Continuous f → Continuous g →
    (∀ s, (∀ i, 0 ≤ s i ∧ s i ≤ 1) → f s ≤ g s) →
    iterInt k f ≤ iterInt k g
  | 0, f, g, _, _, hfg => hfg Fin.elim0 fun i => Fin.elim0 i
  | k + 1, f, g, hf, hg, hfg => by
      have hcf : Continuous (fun s : Fin k → ℝ => ∫ u in (0 : ℝ)..1, f (Fin.snoc s u)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s u => f (Fin.snoc s u)) (hf.comp (continuous_snoc k)) 0 1
      have hcg : Continuous (fun s : Fin k → ℝ => ∫ u in (0 : ℝ)..1, g (Fin.snoc s u)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s u => g (Fin.snoc s u)) (hg.comp (continuous_snoc k)) 0 1
      refine iterInt_mono k hcf hcg fun s hs => ?_
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun u hu => ?_
      · exact (hf.comp ((continuous_snoc k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
      · exact (hg.comp ((continuous_snoc k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
      · exact hfg (Fin.snoc s u) fun i =>
          Fin.lastCases (motive := fun j => 0 ≤ Fin.snoc (α := fun _ => ℝ) s u j ∧ Fin.snoc (α := fun _ => ℝ) s u j ≤ 1)
            (by simpa using hu) (fun j => by simpa [Fin.snoc_castSucc] using hs j) i

lemma iterInt_add : ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ},
    Continuous f → Continuous g →
    iterInt k (fun s => f s + g s) = iterInt k f + iterInt k g
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg => by
      have heq : (fun s : Fin k → ℝ => ∫ u in (0 : ℝ)..1, (f (Fin.snoc s u) + g (Fin.snoc s u))) =
          fun s => (∫ u in (0 : ℝ)..1, f (Fin.snoc s u)) + ∫ u in (0 : ℝ)..1, g (Fin.snoc s u) := by
        ext s
        refine intervalIntegral.integral_add ?_ ?_
        · exact (hf.comp ((continuous_snoc k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
        · exact (hg.comp ((continuous_snoc k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
      change iterInt k _ = iterInt k _ + iterInt k _
      rw [heq]
      exact iterInt_add k
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s u => f (Fin.snoc s u)) (hf.comp (continuous_snoc k)) 0 1)
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s u => g (Fin.snoc s u)) (hg.comp (continuous_snoc k)) 0 1)

lemma iterInt_sum {α : Type*} (S : Finset α) : ∀ (k : ℕ) {f : α → (Fin k → ℝ) → ℝ},
    (∀ a ∈ S, Continuous (f a)) →
    iterInt k (fun s => ∑ a ∈ S, f a s) = ∑ a ∈ S, iterInt k (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k f _
    induction k with
    | zero => simp [iterInt]
    | succ k ih => simpa [iterInt] using ih (f := fun _ _ => 0)
  | @insert a S ha ih =>
    intro k f hf
    simp only [Finset.sum_insert ha]
    rw [iterInt_add k (hf a (Finset.mem_insert_self a S))
      (continuous_finsetSum S fun b hb => hf b (Finset.mem_insert_of_mem hb))]
    rw [ih k fun b hb => hf b (Finset.mem_insert_of_mem hb)]

lemma iterInt_const_mul : ∀ (k : ℕ) (c : ℝ) (f : (Fin k → ℝ) → ℝ),
    iterInt k (fun s => c * f s) = c * iterInt k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
      simp only [iterInt, intervalIntegral.integral_const_mul]
      exact iterInt_const_mul k c _

lemma iterInt_const : ∀ (k : ℕ) (c : ℝ), iterInt k (fun _ : Fin k → ℝ => c) = c
  | 0, _ => rfl
  | k + 1, c => by simp [iterInt, iterInt_const k c]

lemma iterInt_swap : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ → ℝ} {a b : ℝ},
    a ≤ b → Continuous (fun p : (Fin k → ℝ) × ℝ => f p.1 p.2) →
    iterInt k (fun s => ∫ τ in a..b, f s τ) = ∫ τ in a..b, iterInt k (fun s => f s τ)
  | 0, _, _, _, _, _ => rfl
  | k + 1, f, a, b, hab, hf => by
      have hswap : ∀ s : Fin k → ℝ,
          (∫ u in (0 : ℝ)..1, ∫ τ in a..b, f (Fin.snoc s u) τ) =
            ∫ τ in a..b, ∫ u in (0 : ℝ)..1, f (Fin.snoc s u) τ := fun s => by
        simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le hab]
        have hcs : Continuous (fun p : ℝ × ℝ => f (Fin.snoc s p.1) p.2) :=
          hf.comp (((continuous_snoc k).comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
        have hint : MeasureTheory.Integrable (Function.uncurry fun u τ => f (Fin.snoc s u) τ)
            ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
              (MeasureTheory.volume.restrict (Set.Ioc a b))) := by
          rw [MeasureTheory.Measure.prod_restrict]
          exact (hcs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        exact MeasureTheory.integral_integral_swap hint
      change iterInt k _ = _
      have heq : (fun s : Fin k → ℝ => ∫ u in (0 : ℝ)..1, ∫ τ in a..b, f (Fin.snoc s u) τ) =
          fun s => ∫ τ in a..b, ∫ u in (0 : ℝ)..1, f (Fin.snoc s u) τ := funext hswap
      rw [heq]
      refine iterInt_swap k hab (f := fun s τ => ∫ u in (0 : ℝ)..1, f (Fin.snoc s u) τ) ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : (Fin k → ℝ) × ℝ) (u : ℝ) => f (Fin.snoc p.1 u) p.2)
        (hf.comp (((continuous_snoc k).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst))) 0 1

lemma iterInt_pow_prod : ∀ (k : ℕ) (e : Fin k → ℕ),
    iterInt k (fun s : Fin k → ℝ => ∏ i : Fin k, s i ^ e i) =
      ∏ i : Fin k, (1 : ℝ) / ((e i : ℝ) + 1)
  | 0, _ => by simp [iterInt]
  | k + 1, e => by
      have hstep : ∀ s : Fin k → ℝ,
          (∫ u in (0 : ℝ)..1, ∏ i : Fin (k + 1), Fin.snoc s u i ^ e i) =
            (∏ i : Fin k, s i ^ e i.castSucc) * ((1 : ℝ) / ((e (Fin.last k) : ℝ) + 1)) := fun s => by
        have hprod : (fun u : ℝ => ∏ i : Fin (k + 1), Fin.snoc s u i ^ e i) =
            fun u : ℝ => (∏ i : Fin k, s i ^ e i.castSucc) * u ^ e (Fin.last k) := by
          ext u; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc]
        rw [hprod, intervalIntegral.integral_const_mul, integral_pow]
        simp
      change iterInt k _ = _
      simp_rw [hstep]
      have hrew : (fun s : Fin k → ℝ => (∏ i : Fin k, s i ^ e i.castSucc) * ((1 : ℝ) / ((e (Fin.last k) : ℝ) + 1))) =
          fun s => ((1 : ℝ) / ((e (Fin.last k) : ℝ) + 1)) * ∏ i : Fin k, s i ^ e i.castSucc := by
        ext s; ring
      rw [hrew, iterInt_const_mul k, iterInt_pow_prod k (fun i => e i.castSucc),
        Fin.prod_univ_castSucc, mul_comm]

/-- Continuous linear map `X ↦ trace (A * X)` for commuting `trace` with `intervalIntegral`. -/
noncomputable def traceMulCLM (A : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Matrix.trace (A * X)
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X => by simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul] }

lemma trace_mul_integral (A : Matrix ι ι ℂ) (f : ℝ → Matrix ι ι ℂ) (a b : ℝ)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    Matrix.trace (A * ∫ τ in a..b, f τ) = ∫ τ in a..b, Matrix.trace (A * f τ) :=
  ((traceMulCLM A).intervalIntegral_comp_comm hf).symm

lemma trace_mul_left_integral (L : Matrix ι ι ℂ) (f : ℝ → Matrix ι ι ℂ) (a b : ℝ)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    L * ∫ τ in a..b, f τ = ∫ τ in a..b, L * f τ :=
  let lm : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => L * X
        map_add' := fun X Y => Matrix.mul_add L X Y
        map_smul' := fun r X => by simp [Matrix.mul_smul] }
  (lm.intervalIntegral_comp_comm hf).symm

lemma continuous_trace_mul (A : Matrix ι ι ℂ) {α : Type*} [TopologicalSpace α]
    {f : α → Matrix ι ι ℂ} (hf : Continuous f) :
    Continuous (fun a => Matrix.trace (A * f a)) :=
  (traceMulCLM A).continuous.comp hf

lemma insSorted_append : ∀ {l : ℝ} {pre suf : List (ℝ × ℝ × Matrix ι ι ℂ)},
    InsSorted l pre → InsSorted (lastTime l pre) suf → InsSorted l (pre ++ suf)
  | _, [], _, _, hs => hs
  | _, (_, _, _) :: _, _, ⟨h1, h2⟩, hs => ⟨h1, insSorted_append h2 hs⟩

lemma le_lastTime : ∀ {l : ℝ} {pre : List (ℝ × ℝ × Matrix ι ι ℂ)},
    InsSorted l pre → l ≤ lastTime l pre
  | _, [], _ => le_rfl
  | _, (_, _, _) :: _, h => le_trans h.1 (le_lastTime h.2)

lemma lastTime_le_one {l : ℝ} {pre : List (ℝ × ℝ × Matrix ι ι ℂ)}
    (h : InsSorted l pre) : lastTime l pre ≤ 1 := by
  induction pre generalizing l with
  | nil => exact h
  | cons q rest ih => exact ih h.2

lemma head_le_one_of_insSorted {l t c : ℝ} {B : Matrix ι ι ℂ} {rest : List (ℝ × ℝ × Matrix ι ι ℂ)}
    (h : InsSorted l ((t, c, B) :: rest)) : t ≤ 1 :=
  le_trans (le_lastTime h.2) (lastTime_le_one h.2)

lemma insNormLe_append {p q : List (ℝ × ℝ × Matrix ι ι ℂ)}
    (hp : InsNormLe p) (hq : InsNormLe q) : InsNormLe (p ++ q) := fun x hx =>
  (List.mem_append.mp hx).elim (hp x) (hq x)

lemma insNormProd_append (p q : List (ℝ × ℝ × Matrix ι ι ℂ)) :
    insNormProd (p ++ q) = insNormProd p * insNormProd q := by
  simp [insNormProd, List.map_append, List.prod_append]

lemma continuous_toAux_mid (β : ℝ) {α : Type*} [TopologicalSpace α]
    (H : α → Matrix ι ι ℂ) (hH : Continuous H) (cD : ℝ) (D : Matrix ι ι ℂ)
    (pre suf : List (ℝ × ℝ × Matrix ι ι ℂ)) (lo : ℝ) :
    Continuous (fun p : α × ℝ => toAux β (H p.1) lo (pre ++ (p.2, cD, D) :: suf)) := by
  have h1 : Continuous (fun p : α × ℝ => toPre β (H p.1) lo pre) :=
    (continuous_toPre β H hH lo pre).comp continuous_fst
  have h2 : Continuous (fun p : α × ℝ => toAux β (H p.1) (lastTime lo pre) ((p.2, cD, D) :: suf)) := by
    simp only [toAux]
    have he1 : Continuous (fun p : α × ℝ =>
        NormedSpace.exp ((-(p.2 - lastTime lo pre) * β) • H p.1)) :=
      NormedSpace.exp_continuous.comp
        (((continuous_snd.sub continuous_const).neg.mul continuous_const).smul (hH.comp continuous_fst))
    have he2 : Continuous (fun p : α × ℝ => toAux β (H p.1) p.2 suf) := by
      cases suf with
      | nil =>
        exact NormedSpace.exp_continuous.comp
          (((continuous_const.sub continuous_snd).neg.mul continuous_const).smul (hH.comp continuous_fst))
      | cons q rest =>
        rcases q with ⟨tq, cq, Bq⟩
        simp only [toAux]
        exact ((NormedSpace.exp_continuous.comp
          (((continuous_const.sub continuous_snd).neg.mul continuous_const).smul
            (hH.comp continuous_fst))).mul continuous_const).mul
          ((continuous_toAux β H hH tq rest).comp continuous_fst)
    exact (he1.mul continuous_const).mul he2
  have heq : (fun p : α × ℝ => toAux β (H p.1) lo (pre ++ (p.2, cD, D) :: suf)) =
      fun p => toPre β (H p.1) lo pre * toAux β (H p.1) (lastTime lo pre) ((p.2, cD, D) :: suf) :=
    funext fun p => toAux_append β (H p.1) pre ((p.2, cD, D) :: suf) lo
  rw [heq]; exact h1.mul h2

/-- Uniform trace bound for a Duhamel insertion inside `iterInt` using prefix/suffix split. -/
lemma iterInt_duhamel_pre_le {k : ℕ} {β : ℝ}
    {H : (Fin k → ℝ) → Matrix ι ι ℂ} (hH : Continuous H)
    {A D : Matrix ι ι ℂ} {cD : ℝ} (hD : OpNormLe D cD)
    {M : (Fin k → ℝ) → ℝ} (hM_cont : Continuous M)
    (hM_nn : ∀ s, (∀ i, 0 ≤ s i ∧ s i ≤ 1) → 0 ≤ M s)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ (suf pre : List (ℝ × ℝ × Matrix ι ι ℂ)),
      InsSorted 0 pre → InsSorted (lastTime 0 pre) suf → InsNormLe pre → InsNormLe suf →
      (∀ (ins' : List (ℝ × ℝ × Matrix ι ι ℂ)),
        InsSorted 0 ins' → InsNormLe ins' →
        insNormProd ins' = cD * insNormProd pre * insNormProd suf →
        (∀ p ∈ ins', p.2.2 = D ∨ p ∈ pre ∨ p ∈ suf) →
        iterInt k (fun s => M s * ‖Matrix.trace (A * toAux β (H s) 0 ins')‖) ≤
          cD * insNormProd pre * insNormProd suf * K) →
      iterInt k (fun s => M s * ‖Matrix.trace (A * (toPre β (H s) 0 pre *
          duhamelAux β (H s) D (lastTime 0 pre) suf))‖) ≤
        (1 - lastTime 0 pre) * cD * insNormProd pre * insNormProd suf * K := by
  intro suf
  induction suf with
  | nil =>
    intro pre hps hss hnp hns hbound
    set lo := lastTime 0 pre
    have hlo1 : lo ≤ 1 := hss
    have hcont_f : Continuous (fun p : (Fin k → ℝ) × ℝ =>
        M p.1 * ‖Matrix.trace (A * toAux β (H p.1) 0 (pre ++ [(p.2, cD, D)]))‖) :=
      (hM_cont.comp continuous_fst).mul
        (Continuous.norm (continuous_trace_mul A (continuous_toAux_mid β H hH cD D pre [] 0)))
    have hle1 : iterInt k (fun s => M s * ‖Matrix.trace (A * (toPre β (H s) 0 pre *
          duhamelAux β (H s) D lo []))‖) ≤
        iterInt k (fun s => ∫ τ in lo..1,
          M s * ‖Matrix.trace (A * toAux β (H s) 0 (pre ++ [(τ, cD, D)]))‖) := by
      refine iterInt_mono k
        (hM_cont.mul (Continuous.norm (continuous_trace_mul A
          ((continuous_toPre β H hH 0 pre).mul (continuous_duhamelAux β H hH D lo [])))))
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f lo 1)
        fun s hs => ?_
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hM_nn s hs)
      have hcont_τ : Continuous (fun τ : ℝ =>
          toAux β (H s) 0 (pre ++ [(τ, cD, D)])) :=
        (continuous_toAux_mid β H hH cD D pre [] 0).comp (continuous_const.prodMk continuous_id)
      have hcont_d : Continuous (fun τ : ℝ =>
          NormedSpace.exp ((-(τ - lo) * β) • H s) * D *
            NormedSpace.exp ((-(1 - τ) * β) • H s)) :=
        ((NormedSpace.exp_continuous.comp
          (((continuous_id.sub continuous_const).neg.mul continuous_const).smul
            continuous_const)).mul continuous_const).mul
          (NormedSpace.exp_continuous.comp
            (((continuous_const.sub continuous_id).neg.mul continuous_const).smul
              continuous_const))
      have heq_int : toPre β (H s) 0 pre * duhamelAux β (H s) D lo [] =
          ∫ τ in lo..1, toAux β (H s) 0 (pre ++ [(τ, cD, D)]) := by
        rw [duhamelAux, trace_mul_left_integral _ _ lo 1 (hcont_d.intervalIntegrable lo 1)]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [toAux_append]; simp [toAux, lo, Matrix.mul_assoc]
      rw [heq_int, trace_mul_integral A _ lo 1 (hcont_τ.intervalIntegrable lo 1)]
      calc ‖∫ τ in lo..1, Matrix.trace (A * toAux β (H s) 0 (pre ++ [(τ, cD, D)]))‖
          ≤ ∫ τ in lo..1, ‖Matrix.trace (A * toAux β (H s) 0 (pre ++ [(τ, cD, D)]))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hlo1
        _ = _ := rfl
    rw [iterInt_swap k hlo1 hcont_f] at hle1
    have hle2 : (∫ τ in lo..1, iterInt k (fun s =>
          M s * ‖Matrix.trace (A * toAux β (H s) 0 (pre ++ [(τ, cD, D)]))‖)) ≤
        ∫ _τ in lo..1, cD * insNormProd pre * 1 * K := by
      refine intervalIntegral.integral_mono_on hlo1
        ((continuous_iterInt_param k (hcont_f.comp (continuous_snd.prodMk continuous_fst))).intervalIntegrable lo 1)
        intervalIntegrable_const fun τ hτ => ?_
      have hres := hbound (pre ++ [(τ, cD, D)])
        (insSorted_append hps ⟨hτ.1, hτ.2⟩)
        (insNormLe_append hnp (fun p hp => by simp at hp; subst hp; exact hD))
        (by simp [insNormProd_append, insNormProd]; ring)
        (fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact Or.inr (Or.inl hp)
          · simp at hp; subst hp; exact Or.inl rfl)
      simpa [insNormProd] using hres
    calc iterInt k _ ≤ ∫ _τ in lo..1, cD * insNormProd pre * 1 * K := le_trans hle1 hle2
      _ = (1 - lo) * cD * insNormProd pre * insNormProd [] * K := by
          simp [intervalIntegral.integral_const, insNormProd]; ring
  | cons q rest ih =>
    rcases q with ⟨t, cB, B⟩
    intro pre hps hss hnp hns hbound
    set lo := lastTime 0 pre
    have hlot : lo ≤ t := hss.1
    have ht1 : t ≤ 1 := head_le_one_of_insSorted hss
    have hcB : 0 ≤ cB := (hns (t, cB, B) (by simp)).1
    have hcont_f1 : Continuous (fun p : (Fin k → ℝ) × ℝ =>
        M p.1 * ‖Matrix.trace (A * toAux β (H p.1) 0 (pre ++ (p.2, cD, D) :: (t, cB, B) :: rest))‖) :=
      (hM_cont.comp continuous_fst).mul
        (Continuous.norm (continuous_trace_mul A
          (continuous_toAux_mid β H hH cD D pre ((t, cB, B) :: rest) 0)))
    have hcont_f2 : Continuous (fun s : Fin k → ℝ =>
        M s * ‖Matrix.trace (A * (toPre β (H s) 0 (pre ++ [(t, cB, B)]) *
          duhamelAux β (H s) D t rest))‖) :=
      hM_cont.mul (Continuous.norm (continuous_trace_mul A
        ((continuous_toPre β H hH 0 (pre ++ [(t, cB, B)])).mul
          (continuous_duhamelAux β H hH D t rest))))
    have hsplit : iterInt k (fun s => M s * ‖Matrix.trace (A * (toPre β (H s) 0 pre *
          duhamelAux β (H s) D lo ((t, cB, B) :: rest)))‖) ≤
        iterInt k (fun s => ∫ τ in lo..t,
          M s * ‖Matrix.trace (A * toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest))‖) +
        iterInt k (fun s => M s * ‖Matrix.trace (A * (toPre β (H s) 0 (pre ++ [(t, cB, B)]) *
          duhamelAux β (H s) D t rest))‖) := by
      rw [← iterInt_add k
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f1 lo t)
        hcont_f2]
      refine iterInt_mono k
        (hM_cont.mul (Continuous.norm (continuous_trace_mul A
          ((continuous_toPre β H hH 0 pre).mul
            (continuous_duhamelAux β H hH D lo ((t, cB, B) :: rest))))))
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f1 lo t).add hcont_f2)
        fun s hs => ?_
      have hcont_τ : Continuous (fun τ : ℝ =>
          toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest)) :=
        (continuous_toAux_mid β H hH cD D pre ((t, cB, B) :: rest) 0).comp
          (continuous_const.prodMk continuous_id)
      have hcont_d : Continuous (fun τ : ℝ =>
          NormedSpace.exp ((-(τ - lo) * β) • H s) * D *
            NormedSpace.exp ((-(t - τ) * β) • H s) * B * toAux β (H s) t rest) :=
        ((((NormedSpace.exp_continuous.comp
          (((continuous_id.sub continuous_const).neg.mul continuous_const).smul
            continuous_const)).mul continuous_const).mul
          (NormedSpace.exp_continuous.comp
            (((continuous_const.sub continuous_id).neg.mul continuous_const).smul
              continuous_const))).mul continuous_const).mul continuous_const
      have heq1 : toPre β (H s) 0 pre *
          (∫ τ in lo..t, NormedSpace.exp ((-(τ - lo) * β) • H s) * D *
            NormedSpace.exp ((-(t - τ) * β) • H s) * B * toAux β (H s) t rest) =
          ∫ τ in lo..t, toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest) := by
        rw [trace_mul_left_integral _ _ lo t (hcont_d.intervalIntegrable lo t)]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [toAux_append]; simp [toAux, lo, Matrix.mul_assoc]
      have heq2 : toPre β (H s) 0 pre * (NormedSpace.exp ((-(t - lo) * β) • H s) * B *
          duhamelAux β (H s) D t rest) =
          toPre β (H s) 0 (pre ++ [(t, cB, B)]) * duhamelAux β (H s) D t rest := by
        rw [toPre_append_singleton]; simp [lo, Matrix.mul_assoc]
      rw [duhamelAux, Matrix.mul_add, heq1, heq2, Matrix.mul_add, Matrix.trace_add]
      have htri := norm_add_le
        (Matrix.trace (A * ∫ τ in lo..t, toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest)))
        (Matrix.trace (A * (toPre β (H s) 0 (pre ++ [(t, cB, B)]) * duhamelAux β (H s) D t rest)))
      have hnorm_int :
          ‖Matrix.trace (A * ∫ τ in lo..t, toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest))‖ ≤
          ∫ τ in lo..t, ‖Matrix.trace (A * toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest))‖ := by
        rw [trace_mul_integral A _ lo t (hcont_τ.intervalIntegrable lo t)]
        exact intervalIntegral.norm_integral_le_integral_norm hlot
      rw [intervalIntegral.integral_const_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (le_trans htri (add_le_add_left hnorm_int _)) (hM_nn s hs)
    rw [iterInt_swap k hlot hcont_f1] at hsplit
    have hterm1 : (∫ τ in lo..t, iterInt k (fun s =>
          M s * ‖Matrix.trace (A * toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest))‖)) ≤
        (t - lo) * cD * insNormProd pre * insNormProd ((t, cB, B) :: rest) * K := by
      have hle : (∫ τ in lo..t, iterInt k (fun s =>
            M s * ‖Matrix.trace (A * toAux β (H s) 0 (pre ++ (τ, cD, D) :: (t, cB, B) :: rest))‖)) ≤
          ∫ _τ in lo..t, cD * insNormProd pre * insNormProd ((t, cB, B) :: rest) * K := by
        refine intervalIntegral.integral_mono_on hlot
          ((continuous_iterInt_param k (hcont_f1.comp (continuous_snd.prodMk continuous_fst))).intervalIntegrable lo t)
          intervalIntegrable_const fun τ hτ => ?_
        exact hbound (pre ++ (τ, cD, D) :: (t, cB, B) :: rest)
          (insSorted_append hps ⟨hτ.1, hτ.2, hss.2⟩)
          (insNormLe_append hnp fun p hp => by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact hD
            · exact hns (t, cB, B) (by simp)
            · exact hns p (by simp [hp]))
          (by simp [insNormProd_append, insNormProd]; ring)
          (fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact Or.inr (Or.inl hp)
            · simp only [List.mem_cons] at hp
              rcases hp with rfl | rfl | hp
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (List.mem_cons_self ..))
              · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hp)))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
    have hterm2 := ih (pre ++ [(t, cB, B)])
      (insSorted_append hps ⟨hlot, ht1⟩)
      (by rw [lastTime_append_singleton]; exact hss.2)
      (insNormLe_append hnp (fun p hp => by simp at hp; subst hp; exact hns (t, cB, B) (by simp)))
      (fun p hp => hns p (by simp [hp]))
      (fun ins' hs' hn' hprod' hmem' => by
        have hpeq : cD * insNormProd (pre ++ [(t, cB, B)]) * insNormProd rest =
            cD * insNormProd pre * insNormProd ((t, cB, B) :: rest) := by
          simp [insNormProd_append, insNormProd]; ring
        rw [hpeq] at hprod' ⊢
        exact hbound ins' hs' hn' hprod' fun p hp => by
          rcases hmem' p hp with h | h | h
          · exact Or.inl h
          · rcases List.mem_append.mp h with h1 | h2
            · exact Or.inr (Or.inl h1)
            · simp at h2; subst h2; exact Or.inr (Or.inr (by simp))
          · exact Or.inr (Or.inr (by simp [h])))
    rw [lastTime_append_singleton] at hterm2
    have hpeq : cD * insNormProd (pre ++ [(t, cB, B)]) * insNormProd rest =
        cD * insNormProd pre * insNormProd ((t, cB, B) :: rest) := by
      simp [insNormProd_append, insNormProd]; ring
    calc iterInt k _
        ≤ (t - lo) * cD * insNormProd pre * insNormProd ((t, cB, B) :: rest) * K +
          (1 - t) * (cD * insNormProd (pre ++ [(t, cB, B)]) * insNormProd rest) * K := by
          linarith
      _ = (1 - lo) * cD * insNormProd pre * insNormProd ((t, cB, B) :: rest) * K := by
          rw [hpeq]; ring

end Duhamel


/-! ## Section 4: Fermionic Algebra, Bonds, Site Charges, and Partition-Function Bound -/

section Fermions

abbrev Bond (L : ℕ) := Site L × Fin 3

variable {L N : ℕ} [NeZero L]

def backwardNeighbor (x : Site L) (axis : Fin 3) : Site L :=
  fun j => x j - if j = axis then 1 else 0

def bondEndpoints (b : Bond L) : Finset (Site L) :=
  {b.1, forwardNeighbor b.1 b.2}

def crosses (X : Finset (Site L)) (b : Bond L) : Prop :=
  ∃ u ∈ bondEndpoints b, ∃ v ∈ bondEndpoints b, u ∈ X ∧ v ∉ X

instance (X : Finset (Site L)) (b : Bond L) : Decidable (crosses X b) := by
  unfold crosses; infer_instance

lemma forwardNeighbor_ne (hL : 3 ≤ L) (x : Site L) (a : Fin 3) :
    forwardNeighbor x a ≠ x := by
  intro h
  have := congrFun h a
  simp only [forwardNeighbor, ↓reduceIte] at this
  have h10 : (1 : ZMod L) = 0 := by linear_combination this
  have hval := congrArg ZMod.val h10
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero] at hval
  have : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
  omega

lemma backwardNeighbor_ne (hL : 3 ≤ L) (x : Site L) (a : Fin 3) :
    backwardNeighbor x a ≠ x := by
  intro h
  have := congrFun h a
  simp only [backwardNeighbor, ↓reduceIte] at this
  have h10 : (1 : ZMod L) = 0 := by linear_combination -this
  have hval := congrArg ZMod.val h10
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero] at hval
  have : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
  omega

lemma forward_backward_ne (hL : 3 ≤ L) (x : Site L) (a : Fin 3) :
    forwardNeighbor x a ≠ backwardNeighbor x a := by
  intro h
  have := congrFun h a
  simp only [forwardNeighbor, backwardNeighbor, ↓reduceIte] at this
  have h20 : (2 : ZMod L) = 0 := by linear_combination this
  have hval := congrArg ZMod.val h20
  change ((2 : ℕ) : ZMod L).val = (0 : ZMod L).val at hval
  rw [ZMod.val_natCast, ZMod.val_zero] at hval
  have : 2 % L = 2 := Nat.mod_eq_of_lt (by omega)
  omega

lemma bondEndpoints_card (hL : 3 ≤ L) (b : Bond L) :
    (bondEndpoints b).card = 2 := by
  rw [bondEndpoints, Finset.card_pair (forwardNeighbor_ne hL b.1 b.2).symm]

lemma internalBonds_card_le (X : Finset (Site L)) :
    (Finset.univ.filter fun b : Bond L => bondEndpoints b ⊆ X).card ≤ 3 * X.card := by
  have hsub : (Finset.univ.filter fun b : Bond L => bondEndpoints b ⊆ X) ⊆
      X ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Finset.mem_product.mpr ⟨hb (by simp [bondEndpoints]), Finset.mem_univ _⟩
  calc (Finset.univ.filter fun b : Bond L => bondEndpoints b ⊆ X).card
      ≤ (X ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card hsub
    _ = 3 * X.card := by simp [Finset.card_product, mul_comm]

noncomputable def rankCnt (s : Occupation L) (p : Mode L) : ℕ :=
  (s.filter fun q => modeRank q < modeRank p).card

lemma modeRank_injective : Function.Injective (modeRank (L := L)) :=
  (Fintype.equivFin (Mode L)).injective

lemma rankCnt_erase_of_lt {s : Occupation L} {p q : Mode L}
    (hp : p ∈ s) (hlt : modeRank p < modeRank q) :
    rankCnt (s.erase p) q + 1 = rankCnt s q := by
  unfold rankCnt
  have hmem : p ∈ s.filter fun r => modeRank r < modeRank q := Finset.mem_filter.mpr ⟨hp, hlt⟩
  have heq : (s.erase p).filter (fun r => modeRank r < modeRank q) =
      (s.filter fun r => modeRank r < modeRank q).erase p := by
    ext r; simp [and_comm, and_left_comm]
  rw [heq, Finset.card_erase_of_mem hmem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hmem⟩)

lemma rankCnt_erase_of_ge {s : Occupation L} {p q : Mode L}
    (hle : modeRank q ≤ modeRank p) :
    rankCnt (s.erase p) q = rankCnt s q := by
  unfold rankCnt
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hr⟩, hlt⟩ => ⟨hr, hlt⟩,
    fun ⟨hr, hlt⟩ => ⟨⟨fun h => not_lt_of_ge hle (h ▸ hlt), hr⟩, hlt⟩⟩

lemma annihilate_apply (p : Mode L) (i j : Occupation L) :
    annihilate p i j =
      if p ∈ j ∧ i = j.erase p then (-1 : ℂ) ^ rankCnt j p else 0 := rfl

lemma annihilate_conj_apply (p : Mode L) (i j : Occupation L) :
    (annihilate p)ᴴ i j =
      if p ∈ i ∧ j = i.erase p then (-1 : ℂ) ^ rankCnt i p else 0 := by
  simp only [Matrix.conjTranspose_apply, annihilate_apply]
  split_ifs <;> simp

lemma annihilate_mul_self (p : Mode L) : annihilate p * annihilate p = 0 := by
  ext i j
  simp only [Matrix.mul_apply, annihilate_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : p ∈ j ∧ k = j.erase p
  · rw [if_pos h1, h1.2]; simp
  · rw [if_neg h1, mul_zero]

lemma annihilate_conj_mul_self (p : Mode L) :
    (annihilate p)ᴴ * annihilate p = Matrix.diagonal fun s => if p ∈ s then (1 : ℂ) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, annihilate_conj_apply, annihilate_apply, Matrix.diagonal_apply]
  by_cases hj : p ∈ j
  · rw [Finset.sum_eq_single (j.erase p)]
    · by_cases hij : i = j
      · subst hij
        simp only [hj, true_and, and_true, ↓reduceIte, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · have hnot : ¬ (p ∈ i ∧ j.erase p = i.erase p) := by
          rintro ⟨hi, he⟩
          exact hij (by rw [← Finset.insert_erase hi, ← Finset.insert_erase hj, he])
        simp [hj, hij, hnot]
    · intro k _ hk; split_ifs with h1 h2 <;> [exact absurd h2.2 hk; simp; simp; simp]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · by_cases hij : i = j <;> simp [hj, hij]

lemma annihilate_mul_conj_self (p : Mode L) :
    annihilate p * (annihilate p)ᴴ = Matrix.diagonal fun s => if p ∈ s then (0 : ℂ) else 1 := by
  ext i j
  simp only [Matrix.mul_apply, annihilate_conj_apply, annihilate_apply, Matrix.diagonal_apply]
  by_cases hj : p ∈ j
  · have : ∀ k, (if p ∈ k ∧ i = k.erase p then (-1 : ℂ) ^ rankCnt k p else 0) *
        (if p ∈ k ∧ j = k.erase p then (-1 : ℂ) ^ rankCnt k p else 0) = 0 := fun k => by
      by_cases h1 : p ∈ k ∧ j = k.erase p
      · exact absurd (h1.2 ▸ hj) (Finset.notMem_erase p k)
      · rw [if_neg h1, mul_zero]
    simp only [this, Finset.sum_const_zero]
    by_cases hij : i = j <;> simp [hj, hij]
  · rw [Finset.sum_eq_single (insert p j)]
    · have hp_in : p ∈ insert p j := Finset.mem_insert_self p j
      have her_j : (insert p j).erase p = j := Finset.erase_insert hj
      by_cases hij : i = j
      · subst hij
        simp only [hp_in, her_j, true_and, and_self, ↓reduceIte, hj, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · simp [hp_in, her_j, hij]
    · intro k _ hk
      by_cases h1 : p ∈ k ∧ j = k.erase p
      · exfalso; exact hk (by rw [h1.2, Finset.insert_erase h1.1])
      · rw [if_neg h1, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'

lemma annihilate_conj_anticomm {p q : Mode L} (hpq : p ≠ q) :
    (annihilate p)ᴴ * annihilate q = -(annihilate q * (annihilate p)ᴴ) := by
  ext i j
  have hL : ((annihilate p)ᴴ * annihilate q) i j =
      if p ∈ i ∧ q ∈ j ∧ i.erase p = j.erase q then
        (-1 : ℂ) ^ rankCnt i p * (-1 : ℂ) ^ rankCnt j q
      else 0 := by
    simp only [Matrix.mul_apply, annihilate_conj_apply, annihilate_apply]
    by_cases hq : q ∈ j
    · rw [Finset.sum_eq_single (j.erase q)]
      · by_cases hpi : p ∈ i ∧ j.erase q = i.erase p
        · simp [hq, hpi.1, hpi.2.symm]
        · have : ¬ (p ∈ i ∧ i.erase p = j.erase q) := fun ⟨a, b⟩ => hpi ⟨a, b.symm⟩
          simp [hq, hpi, this]
      · intro k _ hk; split_ifs with h1 h2 <;> [exact absurd h2.2 hk; simp; simp; simp]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp [hq]
  have hR : (annihilate q * (annihilate p)ᴴ) i j =
      if p ∈ i ∧ q ∈ j ∧ i.erase p = j.erase q then
        (-1 : ℂ) ^ rankCnt (insert p j) q * (-1 : ℂ) ^ rankCnt (insert p j) p
      else 0 := by
    simp only [Matrix.mul_apply, annihilate_conj_apply, annihilate_apply]
    by_cases h : p ∈ i ∧ q ∈ j ∧ i.erase p = j.erase q
    · rcases h with ⟨hpi, hqj, heq⟩
      have hpj : p ∉ j := fun hp =>
        (Finset.notMem_erase p i) (by rw [heq]; exact Finset.mem_erase.mpr ⟨hpq, hp⟩)
      have hkp : p ∈ insert p j := Finset.mem_insert_self p j
      have hkq : q ∈ insert p j := Finset.mem_insert_of_mem hqj
      have her_p : (insert p j).erase p = j := Finset.erase_insert hpj
      have her_q : (insert p j).erase q = i := by
        rw [Finset.erase_insert_of_ne hpq, ← heq, Finset.insert_erase hpi]
      rw [Finset.sum_eq_single (insert p j)]
      · simp [hpi, hqj, heq, hkq, hkp, her_p, her_q]
      · intro k _ hk
        by_cases h1 : p ∈ k ∧ j = k.erase p
        · exfalso; exact hk (by rw [h1.2, Finset.insert_erase h1.1])
        · rw [if_neg h1, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : q ∈ k ∧ i = k.erase q
      · by_cases h2 : p ∈ k ∧ j = k.erase p
        · exfalso; apply h
          refine ⟨by rw [h1.2]; exact Finset.mem_erase.mpr ⟨hpq, h2.1⟩,
            by rw [h2.2]; exact Finset.mem_erase.mpr ⟨hpq.symm, h1.1⟩,
            by rw [h1.2, h2.2, Finset.erase_right_comm]⟩
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  rw [Matrix.neg_apply, hL, hR]
  split_ifs with h
  · rcases h with ⟨hpi, hqj, heq⟩
    have hpj : p ∉ j := fun hp =>
      (Finset.notMem_erase p i) (by rw [heq]; exact Finset.mem_erase.mpr ⟨hpq, hp⟩)
    have hi_eq : (insert p j).erase q = i := by
      rw [Finset.erase_insert_of_ne hpq, ← heq, Finset.insert_erase hpi]
    have hj_eq : (insert p j).erase p = j := Finset.erase_insert hpj
    have hkp : p ∈ insert p j := Finset.mem_insert_self p j
    have hkq : q ∈ insert p j := Finset.mem_insert_of_mem hqj
    rcases lt_or_gt_of_ne (fun he => hpq (modeRank_injective he)) with hlt | hgt
    · have hc1 : rankCnt i p = rankCnt (insert p j) p := by
        rw [← hi_eq]; exact rankCnt_erase_of_ge hlt.le
      have hc2 : rankCnt j q + 1 = rankCnt (insert p j) q := by
        conv_lhs => rw [← hj_eq]
        exact rankCnt_erase_of_lt hkp hlt
      rw [hc1, ← hc2, pow_succ]; ring
    · have hc1 : rankCnt i p + 1 = rankCnt (insert p j) p := by
        rw [← hi_eq]; exact rankCnt_erase_of_lt hkq hgt
      have hc2 : rankCnt j q = rankCnt (insert p j) q := by
        conv_lhs => rw [← hj_eq]
        exact rankCnt_erase_of_ge hgt.le
      rw [hc2, ← hc1, pow_succ]; ring
  · simp

lemma opNormLe_annihilate (p : Mode L) : OpNormLe (annihilate p) 1 := by
  refine OpNormLe.of_sq_diagonal_le_one (d := fun s => if p ∈ s then 1 else 0) ?_
    (fun s => by split_ifs <;> norm_num)
  rw [annihilate_conj_mul_self]; ext i j; by_cases h : i = j <;> simp [h] <;> split_ifs <;> simp

noncomputable def hopTerm (p q : Mode L) : Matrix (Occupation L) (Occupation L) ℂ :=
  (annihilate p)ᴴ * annihilate q + (annihilate q)ᴴ * annihilate p

lemma hopTerm_isHermitian (p q : Mode L) : (hopTerm p q).IsHermitian := by
  unfold Matrix.IsHermitian hopTerm
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm]

lemma hopTerm_sq {p q : Mode L} (hpq : p ≠ q) :
    hopTerm p q * hopTerm p q =
      Matrix.diagonal fun s => if (p ∈ s) ≠ (q ∈ s) then (1 : ℂ) else 0 := by
  have hsq0 : ∀ {a b : Mode L}, a ≠ b →
      ((annihilate a)ᴴ * annihilate b) * ((annihilate a)ᴴ * annihilate b) = 0 := fun {a b} hab => by
    calc (annihilate a)ᴴ * annihilate b * ((annihilate a)ᴴ * annihilate b)
        = (annihilate a)ᴴ * (annihilate b * (annihilate a)ᴴ) * annihilate b := by
          simp [Matrix.mul_assoc]
      _ = (annihilate a)ᴴ * (-((annihilate a)ᴴ * annihilate b)) * annihilate b := by
          rw [show annihilate b * (annihilate a)ᴴ = -((annihilate a)ᴴ * annihilate b) by
            rw [annihilate_conj_anticomm hab, neg_neg]]
      _ = -(((annihilate a)ᴴ * (annihilate a)ᴴ) * (annihilate b * annihilate b)) := by
          simp [Matrix.mul_assoc]
      _ = 0 := by rw [annihilate_mul_self]; simp
  have hprod : ∀ {a b : Mode L}, a ≠ b →
      ((annihilate a)ᴴ * annihilate b) * ((annihilate b)ᴴ * annihilate a) =
        Matrix.diagonal fun s => if a ∈ s ∧ b ∉ s then (1 : ℂ) else 0 := fun {a b} hab => by
    calc (annihilate a)ᴴ * annihilate b * ((annihilate b)ᴴ * annihilate a)
        = (annihilate a)ᴴ * (annihilate b * (annihilate b)ᴴ) * annihilate a := by
          simp [Matrix.mul_assoc]
      _ = (annihilate a)ᴴ * (Matrix.diagonal fun s => if b ∈ s then (0 : ℂ) else 1) * annihilate a := by
          rw [annihilate_mul_conj_self]
      _ = Matrix.diagonal fun s => if a ∈ s ∧ b ∉ s then (1 : ℂ) else 0 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, annihilate_conj_apply,
            annihilate_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          by_cases hj : a ∈ j
          · rw [Finset.sum_eq_single (j.erase a)]
            · by_cases hij : i = j
              · subst hij
                have hb_er : b ∈ i.erase a ↔ b ∈ i := by simp [hab.symm]
                by_cases hbi : b ∈ i
                · simp [hj, hbi, hb_er]
                · simp only [hj, hbi, hb_er, not_false_eq_true, and_self, and_true, true_and,
                    ↓reduceIte, ← pow_add, ← two_mul, pow_mul]
                  norm_num
              · have hnot : ¬ (a ∈ i ∧ j.erase a = i.erase a) := by
                  rintro ⟨hi, he⟩
                  exact hij (by rw [← Finset.insert_erase hi, ← Finset.insert_erase hj, he])
                simp [hj, hij, hnot]
            · intro k _ hk; split_ifs with h1 h2
              · exact absurd h1.2 hk
              · exact absurd h1.2 hk
              · simp
              · simp
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · by_cases hij : i = j <;> simp [hj, hij]
  unfold hopTerm
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsq0 hpq, hsq0 hpq.symm,
    zero_add, add_zero, hprod hpq, hprod hpq.symm]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hp : p ∈ i <;> by_cases hq : q ∈ i <;> simp [hp, hq]
  · simp [hij]

lemma opNormLe_hopTerm {p q : Mode L} (hpq : p ≠ q) : OpNormLe (hopTerm p q) 1 := by
  refine OpNormLe.of_sq_diagonal_le_one (d := fun s => if (p ∈ s) ≠ (q ∈ s) then 1 else 0) ?_
    (fun s => by split_ifs <;> norm_num)
  rw [(hopTerm_isHermitian p q).eq, hopTerm_sq hpq]
  ext i j; by_cases h : i = j <;> simp [h] <;> split_ifs <;> simp

lemma annihilate_card_shift (p : Mode L) (i j : Occupation L) :
    annihilate p i j ≠ 0 → i.card + 1 = j.card := by
  intro h; simp only [annihilate_apply] at h; split_ifs at h with h1
  · rw [h1.2, Finset.card_erase_of_mem h1.1]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, h1.1⟩)
  · exact absurd rfl h

lemma annihilate_conj_card_shift (p : Mode L) (i j : Occupation L) :
    (annihilate p)ᴴ i j ≠ 0 → i.card = j.card + 1 := by
  intro h; simp only [annihilate_conj_apply] at h; split_ifs at h with h1
  · rw [h1.2, Finset.card_erase_of_mem h1.1]
    exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, h1.1⟩)).symm
  · exact absurd rfl h

lemma annihilate_site_diff (p : Mode L) (i j : Occupation L) (X : Finset (Site L)) :
    annihilate p i j ≠ 0 →
      (i.filter fun r => r.1 ∈ X).card + (if p.1 ∈ X then 1 else 0) =
        (j.filter fun r => r.1 ∈ X).card := by
  intro h; simp only [annihilate_apply] at h; split_ifs at h with h1
  · rw [h1.2]
    by_cases hpX : p.1 ∈ X
    · have hmem : p ∈ j.filter fun r => r.1 ∈ X := Finset.mem_filter.mpr ⟨h1.1, hpX⟩
      have heq : (j.erase p).filter (fun r => r.1 ∈ X) = (j.filter fun r => r.1 ∈ X).erase p := by
        ext r; simp [and_comm, and_left_comm]
      rw [if_pos hpX, heq, Finset.card_erase_of_mem hmem]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hmem⟩)
    · have heq : (j.erase p).filter (fun r => r.1 ∈ X) = j.filter fun r => r.1 ∈ X := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hr⟩, hX⟩ => ⟨hr, hX⟩,
          fun ⟨hr, hX⟩ => ⟨⟨fun he => hpX (he ▸ hX), hr⟩, hX⟩⟩
      rw [if_neg hpX, add_zero, heq]
  · exact absurd rfl h

lemma annihilate_conj_site_diff (p : Mode L) (i j : Occupation L) (X : Finset (Site L)) :
    (annihilate p)ᴴ i j ≠ 0 →
      (i.filter fun r => r.1 ∈ X).card =
        (j.filter fun r => r.1 ∈ X).card + (if p.1 ∈ X then 1 else 0) := by
  intro h
  have h' : annihilate p j i ≠ 0 := by
    intro h0; apply h; simp [Matrix.conjTranspose_apply, h0]
  exact (annihilate_site_diff p j i X h').symm

lemma restrictToSector_mul_left {A B : Matrix (Occupation L) (Occupation L) ℂ}
    (hA : ∀ i j, A i j ≠ 0 → i.card = j.card) :
    restrictToSector (N := N) (A * B) = restrictToSector A * restrictToSector B := by
  ext s t
  simp only [restrictToSector, Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  calc ∑ k : Sector L N, A s.val k.val * B k.val t.val
      = ∑ k ∈ Finset.univ.image (Subtype.val : Sector L N → Occupation L), A s.val k * B k t.val := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    _ = ∑ k : Occupation L, A s.val k * B k t.val := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have hne : k.card ≠ N := fun hc => hk (Finset.mem_image.mpr ⟨⟨k, hc⟩, Finset.mem_univ _, rfl⟩)
        have h0 : A s.val k = 0 := by
          by_contra hne0; exact hne (by rw [← hA s.val k hne0, s.property])
        rw [h0, zero_mul]

lemma restrictToSector_sum {α : Type*} (S : Finset α) (f : α → Matrix (Occupation L) (Occupation L) ℂ) :
    restrictToSector (N := N) (∑ a ∈ S, f a) = ∑ a ∈ S, restrictToSector (f a) := by
  ext s t; simp [restrictToSector, Matrix.submatrix_apply, Matrix.sum_apply]

lemma restrictToSector_real_smul (r : ℝ) (A : Matrix (Occupation L) (Occupation L) ℂ) :
    restrictToSector (N := N) (r • A) = r • restrictToSector A := by
  ext s t; simp [restrictToSector]

lemma restrictToSector_conjTranspose (A : Matrix (Occupation L) (Occupation L) ℂ) :
    restrictToSector (N := N) Aᴴ = (restrictToSector A)ᴴ := by
  ext s t; simp [restrictToSector]

noncomputable def bondOp (t : ℝ) (b : Bond L) : Matrix (Sector L N) (Sector L N) ℂ :=
  restrictToSector ((-t) • ∑ spin : Fin 2, hopTerm (b.1, spin) (forwardNeighbor b.1 b.2, spin))

lemma restrictToSector_kinetic (t : ℝ) :
    restrictToSector (N := N) (kinetic t) = ∑ b : Bond L, bondOp t b := by
  unfold kinetic bondOp hopTerm
  rw [restrictToSector_real_smul, restrictToSector_sum, Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [restrictToSector_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [restrictToSector_real_smul]

lemma bondOp_isHermitian (t : ℝ) (b : Bond L) : (bondOp (N := N) t b).IsHermitian := by
  unfold bondOp Matrix.IsHermitian
  rw [← restrictToSector_conjTranspose, Matrix.conjTranspose_smul,
    show star (-t) = -t from rfl, Matrix.conjTranspose_sum]
  congr 2
  refine Finset.sum_congr rfl fun spin _ => (hopTerm_isHermitian _ _).eq

lemma opNormLe_bondOp (hL : 3 ≤ L) (t : ℝ) (b : Bond L) :
    OpNormLe (bondOp (N := N) t b) (2 * |t|) := by
  have hsum : OpNormLe (∑ spin : Fin 2, hopTerm (b.1, spin) (forwardNeighbor b.1 b.2, spin)) 2 := by
    have h := OpNormLe.sum Finset.univ
      (fun spin : Fin 2 => hopTerm (b.1, spin) (forwardNeighbor b.1 b.2, spin))
      (fun _ => (1 : ℝ))
      (fun spin _ => opNormLe_hopTerm (fun he => forwardNeighbor_ne hL b.1 b.2 (congrArg Prod.fst he).symm))
    simpa using h
  have hsm := hsum.real_smul (-t)
  have hres := hsm.of_submatrix (Subtype.val_injective (p := fun s : Occupation L => s.card = N))
  rw [abs_neg, mul_comm] at hres; exact hres

noncomputable def subsetCharge (X : Finset (Site L)) : Matrix (Sector L N) (Sector L N) ℂ :=
  Matrix.diagonal fun s => ((s.val.filter fun p => p.1 ∈ X).card : ℂ)

noncomputable def subsetParity (X : Finset (Site L)) : Matrix (Sector L N) (Sector L N) ℂ :=
  Matrix.diagonal fun s => (-1 : ℂ) ^ (s.val.filter fun p => p.1 ∈ X).card

lemma subsetCharge_eq_sum (X : Finset (Site L)) :
    subsetCharge (L := L) (N := N) X = ∑ x ∈ X, siteCharge x := by
  ext s t
  simp only [subsetCharge, siteCharge, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, ← Nat.cast_sum]
    congr 1
    have : s.val.filter (fun p => p.1 ∈ X) =
        X.biUnion fun x => s.val.filter (fun p => p.1 = x) := by
      ext p; simp [and_comm]
    rw [this, Finset.card_biUnion]
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hxy ?_
    rw [← (Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
  · simp [hst]

lemma commute_subsetCharge_of_conserves {V : Matrix (Sector L N) (Sector L N) ℂ}
    (hV : ConservesSiteCharge V) (X : Finset (Site L)) :
    Commute V (subsetCharge X) := by
  rw [subsetCharge_eq_sum]
  exact Commute.sum_right X _ _ fun x _ => hV x

lemma commute_subsetParity_of_commute_charge {A : Matrix (Sector L N) (Sector L N) ℂ}
    {X : Finset (Site L)} (h : Commute A (subsetCharge X)) :
    Commute A (subsetParity X) := by
  change A * subsetParity X = subsetParity X * A
  ext s t
  have hst := congrFun (congrFun h.eq s) t
  simp only [subsetCharge, subsetParity, Matrix.mul_diagonal, Matrix.diagonal_mul] at hst ⊢
  by_cases hA : A s t = 0
  · simp [hA]
  · have hq : ((s.val.filter fun p => p.1 ∈ X).card : ℂ) =
        ((t.val.filter fun p => p.1 ∈ X).card : ℂ) :=
      mul_left_cancel₀ hA (by linear_combination -hst)
    have hqn : (s.val.filter fun p => p.1 ∈ X).card =
        (t.val.filter fun p => p.1 ∈ X).card := by exact_mod_cast hq
    rw [hqn, mul_comm]

lemma subsetParity_sq (X : Finset (Site L)) :
    subsetParity (L := L) (N := N) X * subsetParity X = 1 := by
  ext s t
  simp only [subsetParity, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp only [↓reduceIte, ← pow_add, ← two_mul, pow_mul]; norm_num
  · simp [h]

lemma bondOp_site_diff (t : ℝ) (b : Bond L) (X : Finset (Site L)) (s u : Sector L N)
    (hne : bondOp t b s u ≠ 0) :
    let q := fun w : Sector L N => (w.val.filter fun p => p.1 ∈ X).card
    (q s = q u) ∨ (q s = q u + 1) ∨ (q s + 1 = q u) := by
  simp only [bondOp, restrictToSector, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul] at hne
  have hsum_ne : ∑ spin : Fin 2, hopTerm (b.1, spin) (forwardNeighbor b.1 b.2, spin) s.val u.val ≠ 0 :=
    by rw [Complex.real_smul] at hne; exact right_ne_zero_of_mul hne
  obtain ⟨spin, _, hsp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  simp only [hopTerm, Matrix.add_apply] at hsp
  have hpair : ∀ (x y : Site L),
      ((annihilate (x, spin))ᴴ * annihilate (y, spin)) s.val u.val ≠ 0 →
      (s.val.filter fun p => p.1 ∈ X).card + (if y ∈ X then 1 else 0) =
        (u.val.filter fun p => p.1 ∈ X).card + (if x ∈ X then 1 else 0) := by
    intro x y hxy
    simp only [Matrix.mul_apply] at hxy
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    have h1 := annihilate_conj_site_diff (x, spin) s.val k X (left_ne_zero_of_mul hk)
    have h2 := annihilate_site_diff (y, spin) k u.val X (right_ne_zero_of_mul hk)
    dsimp only at h1 h2; omega
  by_cases h1 : ((annihilate (b.1, spin))ᴴ * annihilate (forwardNeighbor b.1 b.2, spin)) s.val u.val ≠ 0
  · have := hpair b.1 (forwardNeighbor b.1 b.2) h1
    by_cases ha : b.1 ∈ X <;> by_cases hb : forwardNeighbor b.1 b.2 ∈ X <;> simp [ha, hb] at this <;> dsimp only <;> omega
  · push Not at h1; rw [h1, zero_add] at hsp
    have := hpair (forwardNeighbor b.1 b.2) b.1 hsp
    by_cases ha : b.1 ∈ X <;> by_cases hb : forwardNeighbor b.1 b.2 ∈ X <;> simp [ha, hb] at this <;> dsimp only <;> omega

lemma bondOp_commute_subsetCharge_of_not_crosses (t : ℝ) (b : Bond L) (X : Finset (Site L))
    (hnc : ¬ crosses X b) :
    Commute (subsetCharge (N := N) X) (bondOp t b) := by
  change subsetCharge X * bondOp t b = bondOp t b * subsetCharge X
  ext s u
  simp only [subsetCharge, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hne : bondOp t b s u = 0
  · simp [hne]
  · simp only [bondOp, restrictToSector, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul] at hne
    obtain ⟨spin, _, hsp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [Complex.real_smul] at hne; exact right_ne_zero_of_mul hne)
    simp only [hopTerm, Matrix.add_apply] at hsp
    have hiff : b.1 ∈ X ↔ forwardNeighbor b.1 b.2 ∈ X := by
      constructor
      · intro h1; by_contra h2; exact hnc ⟨b.1, by simp [bondEndpoints], forwardNeighbor b.1 b.2, by simp [bondEndpoints], h1, h2⟩
      · intro h2; by_contra h1; exact hnc ⟨forwardNeighbor b.1 b.2, by simp [bondEndpoints], b.1, by simp [bondEndpoints], h2, h1⟩
    have hpair : ∀ (x y : Site L), (x ∈ X ↔ y ∈ X) →
        ((annihilate (x, spin))ᴴ * annihilate (y, spin)) s.val u.val ≠ 0 →
        (s.val.filter fun p => p.1 ∈ X).card = (u.val.filter fun p => p.1 ∈ X).card := by
      intro x y hxy hne'
      simp only [Matrix.mul_apply] at hne'
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      have h1 := annihilate_conj_site_diff (x, spin) s.val k X (left_ne_zero_of_mul hk)
      have h2 := annihilate_site_diff (y, spin) k u.val X (right_ne_zero_of_mul hk)
      by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [hx, hy] at h1 h2 hxy ⊢ <;> omega
    have hq : (s.val.filter fun p => p.1 ∈ X).card = (u.val.filter fun p => p.1 ∈ X).card := by
      by_cases h1 : ((annihilate (b.1, spin))ᴴ * annihilate (forwardNeighbor b.1 b.2, spin)) s.val u.val ≠ 0
      · exact hpair _ _ hiff h1
      · push Not at h1; rw [h1, zero_add] at hsp; exact hpair _ _ hiff.symm hsp
    rw [hq, mul_comm]

lemma bondOp_anticomm_subsetParity_of_crosses (t : ℝ) (b : Bond L) (X : Finset (Site L))
    (hc : crosses X b) :
    subsetParity (N := N) X * bondOp t b * subsetParity X = -bondOp t b := by
  ext s u
  simp only [subsetParity, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  by_cases hne : bondOp t b s u = 0
  · simp [hne]
  · simp only [bondOp, restrictToSector, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul] at hne
    obtain ⟨spin, _, hsp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [Complex.real_smul] at hne; exact right_ne_zero_of_mul hne)
    simp only [hopTerm, Matrix.add_apply] at hsp
    have hxor : (b.1 ∈ X) ≠ (forwardNeighbor b.1 b.2 ∈ X) := by
      obtain ⟨x, hx, y, hy, hxX, hyX⟩ := hc
      simp only [bondEndpoints, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> intro he <;> simp_all
    have hpair : ∀ (x y : Site L), (x ∈ X) ≠ (y ∈ X) →
        ((annihilate (x, spin))ᴴ * annihilate (y, spin)) s.val u.val ≠ 0 →
        (s.val.filter fun p => p.1 ∈ X).card = (u.val.filter fun p => p.1 ∈ X).card + 1 ∨
        (s.val.filter fun p => p.1 ∈ X).card + 1 = (u.val.filter fun p => p.1 ∈ X).card := by
      intro x y hxy hne'
      simp only [Matrix.mul_apply] at hne'
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      have h1 := annihilate_conj_site_diff (x, spin) s.val k X (left_ne_zero_of_mul hk)
      have h2 := annihilate_site_diff (y, spin) k u.val X (right_ne_zero_of_mul hk)
      by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
      · exact absurd (by simp [hx, hy]) hxy
      · simp [hx, hy] at h1 h2; left; omega
      · simp [hx, hy] at h1 h2; right; omega
      · exact absurd (by simp [hx, hy]) hxy
    have hdiff : (s.val.filter fun p => p.1 ∈ X).card = (u.val.filter fun p => p.1 ∈ X).card + 1 ∨
        (s.val.filter fun p => p.1 ∈ X).card + 1 = (u.val.filter fun p => p.1 ∈ X).card := by
      by_cases h1 : ((annihilate (b.1, spin))ᴴ * annihilate (forwardNeighbor b.1 b.2, spin)) s.val u.val ≠ 0
      · exact hpair _ _ hxor h1
      · push Not at h1; rw [h1, zero_add] at hsp; exact hpair _ _ hxor.symm hsp
    have hsign : (-1 : ℂ) ^ (s.val.filter fun p => p.1 ∈ X).card *
        (-1 : ℂ) ^ (u.val.filter fun p => p.1 ∈ X).card = -1 := by
      rw [← pow_add]
      rcases hdiff with h | h
      · rw [h, show (u.val.filter fun p => p.1 ∈ X).card + 1 +
            (u.val.filter fun p => p.1 ∈ X).card =
            2 * (u.val.filter fun p => p.1 ∈ X).card + 1 by omega, pow_succ, pow_mul]; norm_num
      · rw [← h, show (s.val.filter fun p => p.1 ∈ X).card +
            ((s.val.filter fun p => p.1 ∈ X).card + 1) =
            2 * (s.val.filter fun p => p.1 ∈ X).card + 1 by omega, pow_succ, pow_mul]; norm_num
    calc (-1 : ℂ) ^ (s.val.filter fun p => p.1 ∈ X).card * bondOp t b s u *
          (-1 : ℂ) ^ (u.val.filter fun p => p.1 ∈ X).card
        = ((-1 : ℂ) ^ (s.val.filter fun p => p.1 ∈ X).card *
            (-1 : ℂ) ^ (u.val.filter fun p => p.1 ∈ X).card) * bondOp t b s u := by ring
      _ = -bondOp t b s u := by rw [hsign]; ring

noncomputable def pairFullOp (p q : ModePair L) : Matrix (Occupation L) (Occupation L) ℂ :=
  (annihilate p.val.1)ᴴ * (annihilate p.val.2)ᴴ * annihilate q.val.2 * annihilate q.val.1

noncomputable def pairOp (p q : ModePair L) : Matrix (Sector L N) (Sector L N) ℂ :=
  restrictToSector (pairFullOp p q)

def pairCharge (p q : ModePair L) (x : Site L) : ℤ :=
  (if p.val.1.1 = x then 1 else 0) + (if p.val.2.1 = x then 1 else 0) -
  (if q.val.1.1 = x then 1 else 0) - (if q.val.2.1 = x then 1 else 0)

lemma opNormLe_pairOp (p q : ModePair L) : OpNormLe (pairOp (N := N) p q) 1 := by
  have h1 := (opNormLe_annihilate p.val.1).conjTranspose
  have h2 := (opNormLe_annihilate p.val.2).conjTranspose
  have h3 := opNormLe_annihilate q.val.2
  have h4 := opNormLe_annihilate q.val.1
  have hfull : OpNormLe (pairFullOp p q) 1 := by
    simpa [pairFullOp] using ((h1.mul h2).mul h3).mul h4
  exact hfull.of_submatrix Subtype.val_injective

lemma pairOp_conjTranspose (p q : ModePair L) :
    (pairOp (N := N) p q)ᴴ = pairOp q p := by
  unfold pairOp pairFullOp
  rw [← restrictToSector_conjTranspose]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma pairOp_charge_shift (p q : ModePair L) (X : Finset (Site L)) :
    subsetCharge (N := N) X * pairOp p q - pairOp p q * subsetCharge X =
      ((∑ x ∈ X, pairCharge p q x : ℤ) : ℂ) • pairOp p q := by
  ext s u
  simp only [Matrix.sub_apply, subsetCharge, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hne : pairOp p q s u = 0
  · simp [hne]
  · simp only [pairOp, pairFullOp, restrictToSector, Matrix.submatrix_apply, Matrix.mul_assoc,
      Matrix.mul_apply] at hne
    obtain ⟨k1, _, hk1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := annihilate_conj_site_diff p.val.1 s.val k1 X (left_ne_zero_of_mul hk1)
    obtain ⟨k2, _, hk2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk1)
    have h2 := annihilate_conj_site_diff p.val.2 k1 k2 X (left_ne_zero_of_mul hk2)
    obtain ⟨k3, _, hk3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk2)
    have h3 := annihilate_site_diff q.val.2 k2 k3 X (left_ne_zero_of_mul hk3)
    have h4 := annihilate_site_diff q.val.1 k3 u.val X (right_ne_zero_of_mul hk3)
    have hsum_q : ∑ x ∈ X, pairCharge p q x =
        ((if p.val.1.1 ∈ X then (1 : ℤ) else 0) + (if p.val.2.1 ∈ X then 1 else 0) -
         (if q.val.1.1 ∈ X then 1 else 0) - (if q.val.2.1 ∈ X then 1 else 0)) := by
      simp [pairCharge, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiff : ((s.val.filter fun r => r.1 ∈ X).card : ℤ) -
        ((u.val.filter fun r => r.1 ∈ X).card : ℤ) = ∑ x ∈ X, pairCharge p q x := by
      rw [hsum_q]
      have h1z : ((s.val.filter fun r => r.1 ∈ X).card : ℤ) =
          ((k1.filter fun r => r.1 ∈ X).card : ℤ) + (if p.val.1.1 ∈ X then 1 else 0) := by
        exact_mod_cast h1
      have h2z : ((k1.filter fun r => r.1 ∈ X).card : ℤ) =
          ((k2.filter fun r => r.1 ∈ X).card : ℤ) + (if p.val.2.1 ∈ X then 1 else 0) := by
        exact_mod_cast h2
      have h3z : ((k2.filter fun r => r.1 ∈ X).card : ℤ) + (if q.val.2.1 ∈ X then 1 else 0) =
          ((k3.filter fun r => r.1 ∈ X).card : ℤ) := by
        exact_mod_cast h3
      have h4z : ((k3.filter fun r => r.1 ∈ X).card : ℤ) + (if q.val.1.1 ∈ X then 1 else 0) =
          ((u.val.filter fun r => r.1 ∈ X).card : ℤ) := by
        exact_mod_cast h4
      omega
    have hdiff_c : ((s.val.filter fun r => r.1 ∈ X).card : ℂ) -
        ((u.val.filter fun r => r.1 ∈ X).card : ℂ) = ((∑ x ∈ X, pairCharge p q x : ℤ) : ℂ) := by
      exact_mod_cast hdiff
    linear_combination pairOp p q s u * hdiff_c

noncomputable def ham (V : Matrix (Sector L N) (Sector L N) ℂ) (t : ℝ) (w : Bond L → ℝ) :
    Matrix (Sector L N) (Sector L N) ℂ :=
  V + ∑ b : Bond L, w b • bondOp t b

lemma ham_isHermitian {V : Matrix (Sector L N) (Sector L N) ℂ} (hV : V.IsHermitian)
    (t : ℝ) (w : Bond L → ℝ) : (ham V t w).IsHermitian := by
  unfold ham Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, hV.eq, Matrix.conjTranspose_sum]
  congr 1; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_smul, show star (w b) = w b from rfl, (bondOp_isHermitian t b).eq]

lemma ham_ones_eq {V : Matrix (Sector L N) (Sector L N) ℂ} (t : ℝ) :
    ham V t (fun _ => 1) = restrictToSector (kinetic t) + V := by
  simp [ham, restrictToSector_kinetic, add_comm]

lemma trace_bondOp_exp_eq_zero_of_parity [Nonempty (Sector L N)]
    {A : Matrix (Sector L N) (Sector L N) ℂ} (hA : A.IsHermitian)
    {X : Finset (Site L)} (hcomm : Commute A (subsetParity X))
    {t : ℝ} {b : Bond L} (hcr : crosses X b) (β : ℝ) :
    Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • A)) = 0 := by
  set P := subsetParity (L := L) (N := N) X
  have hP2 : P * P = 1 := subsetParity_sq X
  have hPe : Commute P (NormedSpace.exp ((-β) • A)) := commute_exp_smul hcomm.symm (-β)
  have hneg : Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • A)) =
      -Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • A)) := by
    calc Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • A))
        = Matrix.trace ((P * P) * (bondOp t b * NormedSpace.exp ((-β) • A))) := by rw [hP2, Matrix.one_mul]
      _ = Matrix.trace ((P * (bondOp t b * NormedSpace.exp ((-β) • A))) * P) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace ((P * bondOp t b * P) * NormedSpace.exp ((-β) • A)) := by
          rw [Matrix.mul_assoc P, Matrix.mul_assoc (bondOp t b), hPe.eq.symm]
          simp [Matrix.mul_assoc]
      _ = -Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • A)) := by
          rw [bondOp_anticomm_subsetParity_of_crosses t b X hcr, Matrix.neg_mul, Matrix.trace_neg]
  have : (2 : ℂ) * Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • A)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

/-- The `c = 3` partition-function ratio bound via Peierls–Bogoliubov + Weyl. -/
lemma partition_bound [Nonempty (Sector L N)] (hL : 3 ≤ L)
    {V : Matrix (Sector L N) (Sector L N) ℂ} (hV : V.IsHermitian) (hVc : ConservesSiteCharge V)
    {t β : ℝ} (hβ : 0 < β)
    (X Y : Finset (Site L)) (hXY : Disjoint X Y)
    (w : Bond L → ℝ)
    (hw_range : ∀ b, 0 ≤ w b ∧ w b ≤ 1)
    (hw_cX : ∀ b, crosses X b → w b = 0)
    (hw_cY : ∀ b, crosses Y b → w b = 0)
    (hw_out : ∀ b, Disjoint (bondEndpoints b) (X ∪ Y) → w b = 1) :
    (Matrix.trace (NormedSpace.exp ((-β) • ham V t w))).re ≤
      Real.exp (3 * β * |t| * ((X.card + Y.card : ℕ) : ℝ)) *
        (Matrix.trace (NormedSpace.exp ((-β) • ham V t (fun _ => 1)))).re := by
  let E_int : Finset (Bond L) :=
    Finset.univ.filter fun b => bondEndpoints b ⊆ X ∨ bondEndpoints b ⊆ Y
  let E_bnd : Finset (Bond L) :=
    Finset.univ.filter fun b => crosses X b ∨ crosses Y b
  let E_out : Finset (Bond L) :=
    Finset.univ.filter fun b => Disjoint (bondEndpoints b) (X ∪ Y)
  have hdisj_int_bnd : Disjoint E_int E_bnd := by
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    simp only [E_int, E_bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
    rcases hb1 with hX | hY <;> rcases hb2 with ⟨u, hu, v, hv, hu', hv'⟩ | ⟨u, hu, v, hv, hu', hv'⟩
    · exact hv' (hX hv)
    · exact Finset.disjoint_left.mp hXY (hX hu) hu'
    · exact Finset.disjoint_left.mp hXY hu' (hY hu)
    · exact hv' (hY hv)
  have hcover : ∀ b : Bond L, b ∈ E_int ∨ b ∈ E_bnd ∨ b ∈ E_out := fun b => by
    simp only [E_int, E_bnd, E_out, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hX : ∀ u ∈ bondEndpoints b, u ∈ X
    · exact Or.inl (Or.inl hX)
    · by_cases hY : ∀ u ∈ bondEndpoints b, u ∈ Y
      · exact Or.inl (Or.inr hY)
      · push Not at hX hY
        by_cases hX1 : ∃ u ∈ bondEndpoints b, u ∈ X
        · obtain ⟨u, hu, huX⟩ := hX1; obtain ⟨v, hv, hvX⟩ := hX
          exact Or.inr (Or.inl (Or.inl ⟨u, hu, v, hv, huX, hvX⟩))
        · by_cases hY1 : ∃ u ∈ bondEndpoints b, u ∈ Y
          · obtain ⟨u, hu, huY⟩ := hY1; obtain ⟨v, hv, hvY⟩ := hY
            exact Or.inr (Or.inl (Or.inr ⟨u, hu, v, hv, huY, hvY⟩))
          · push Not at hX1 hY1
            exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun u hu hmem =>
              (Finset.mem_union.mp hmem).elim (hX1 u hu) (hY1 u hu)))
  have hEint_card : E_int.card ≤ 3 * (X.card + Y.card) := by
    have hsub : E_int ⊆ (Finset.univ.filter fun b : Bond L => bondEndpoints b ⊆ X) ∪
        (Finset.univ.filter fun b : Bond L => bondEndpoints b ⊆ Y) := by
      intro b hb; simp only [E_int, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_union.mpr (hb.imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    calc E_int.card
        ≤ (Finset.univ.filter fun b : Bond L => bondEndpoints b ⊆ X).card +
            (Finset.univ.filter fun b : Bond L => bondEndpoints b ⊆ Y).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ ≤ 3 * X.card + 3 * Y.card := add_le_add (internalBonds_card_le X) (internalBonds_card_le Y)
      _ = 3 * (X.card + Y.card) := by ring
  -- Bound 1: compare to A₀ (only E_out turned on)
  let w0 : Bond L → ℝ := fun b => if b ∈ E_out then 1 else 0
  have hA0_le : (Matrix.trace (NormedSpace.exp ((-β) • ham V t w0))).re ≤
      (Matrix.trace (NormedSpace.exp ((-β) • ham V t (fun _ => 1)))).re := by
    have hA0_h : ((-β) • ham V t w0).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star (-β) = -β from rfl, (ham_isHermitian hV t w0).eq]
    have hB_eq : (-β) • ham V t (fun _ => 1) = (-β) • ham V t w0 +
        (-β) • ∑ b ∈ Finset.univ.filter (· ∉ E_out), bondOp t b := by
      rw [← smul_add]; congr 1
      simp only [ham, add_assoc]; congr 1
      rw [show ∑ b : Bond L, (1 : ℝ) • bondOp t b =
          ∑ b ∈ E_out, bondOp t b + ∑ b ∈ Finset.univ.filter (· ∉ E_out), bondOp t b by
        simpa using (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E_out) (bondOp t)).symm]
      congr 1
      have hEf : E_out = Finset.univ.filter (· ∈ E_out) := by ext b; simp
      conv_lhs => rw [hEf]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ E_out <;> simp [w0, hb]
    have hB_h : ((-β) • ∑ b ∈ Finset.univ.filter (· ∉ E_out), bondOp (N := N) t b).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star (-β) = -β from rfl, Matrix.conjTranspose_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => (bondOp_isHermitian t b).eq
    have htr0 : (Matrix.trace (((-β) • ∑ b ∈ Finset.univ.filter (· ∉ E_out), bondOp t b) *
        NormedSpace.exp ((-β) • ham V t w0))).re = 0 := by
      rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
      suffices h : ∑ b ∈ Finset.univ.filter (· ∉ E_out),
          Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • ham V t w0)) = 0 by
        rw [h, smul_zero, Complex.zero_re]
      refine Finset.sum_eq_zero fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_out] at hb
      have hne : ∃ x ∈ bondEndpoints b, x ∈ X ∪ Y := by
        by_contra hnone; push Not at hnone
        exact hb (Finset.disjoint_left.mpr fun x hx hxy => hnone x hx hxy)
      obtain ⟨x, hx, hxy⟩ := hne
      have hcrx : crosses {x} b := by
        obtain ⟨y, hy, hne_xy⟩ : ∃ y ∈ bondEndpoints b, y ≠ x := by
          have hc := bondEndpoints_card hL b
          have hsub : ∃ y ∈ (bondEndpoints b).erase x, True := by
            have hpos : 0 < ((bondEndpoints b).erase x).card := by
              rw [Finset.card_erase_of_mem hx, hc]; omega
            obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos; exact ⟨y, hy, trivial⟩
          obtain ⟨y, hy, _⟩ := hsub
          exact ⟨y, Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1⟩
        exact ⟨x, hx, y, hy, Finset.mem_singleton_self x, by simp [hne_xy]⟩
      have hcomm_x : Commute (ham V t w0) (subsetParity {x}) := by
        have hVcomm : Commute V (subsetParity {x}) :=
          commute_subsetParity_of_commute_charge (commute_subsetCharge_of_conserves hVc {x})
        have hScomm : Commute (∑ b' : Bond L, w0 b' • bondOp (N := N) t b') (subsetParity {x}) := by
          refine Commute.sum_left Finset.univ (fun b' => w0 b' • bondOp (N := N) t b') (subsetParity {x}) fun b' _ => ?_
          by_cases hb' : b' ∈ E_out
          · dsimp only [w0]; rw [if_pos hb', one_smul]
            have hnc : ¬ crosses {x} b' := by
              rintro ⟨u, hu, _, _, huX, _⟩
              simp only [Finset.mem_singleton] at huX; subst huX
              simp only [E_out, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
              exact Finset.disjoint_left.mp hb' hu hxy
            exact commute_subsetParity_of_commute_charge
              (bondOp_commute_subsetCharge_of_not_crosses (N := N) t b' {x} hnc).symm
          · dsimp only [w0]; rw [if_neg hb', zero_smul]; exact Commute.zero_left _
        exact hVcomm.add_left hScomm
      exact trace_bondOp_exp_eq_zero_of_parity (ham_isHermitian hV t w0) hcomm_x hcrx β
    have hpb := peierls_bogoliubov hA0_h hB_h
    rw [htr0, zero_div, Real.exp_zero, mul_one, ← hB_eq] at hpb
    exact hpb
  have hbound1 : (Matrix.trace (NormedSpace.exp ((-β) • ham V t w))).re ≤
      Real.exp (2 * β * |t| * ∑ b ∈ E_int, w b) *
        (Matrix.trace (NormedSpace.exp ((-β) • ham V t (fun _ => 1)))).re := by
    have hdiff' : ∀ b ∈ E_int, (β * w b) • bondOp (N := N) t b = (β * (w b - w0 b)) • bondOp (N := N) t b := by
      intro b hb; congr 1
      have hno : b ∉ E_out := fun ho => by
        simp only [E_int, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [E_out, Finset.mem_filter, Finset.mem_univ, true_and] at ho
        obtain ⟨u, hu⟩ : (bondEndpoints b).Nonempty := Finset.card_pos.mp (by rw [bondEndpoints_card hL]; omega)
        rcases hb with hX | hY
        · exact Finset.disjoint_left.mp ho hu (Finset.mem_union_left _ (hX hu))
        · exact Finset.disjoint_left.mp ho hu (Finset.mem_union_right _ (hY hu))
      simp [w0, hno]
    have hdiff_eq : β • ham V t w - β • ham V t w0 =
        ∑ b ∈ E_int, (β * w b) • bondOp t b := by
      rw [← smul_sub]
      simp only [ham, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul, Finset.smul_sum, smul_smul]
      rw [show (∑ b : Bond L, (β * (w b - w0 b)) • bondOp t b) =
          ∑ b ∈ E_int, (β * (w b - w0 b)) • bondOp t b by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        rcases hcover b with h | h | h
        · exact absurd h hb
        · simp only [E_bnd, Finset.mem_filter, Finset.mem_univ, true_and] at h
          have hwb : w b = 0 := h.elim (hw_cX b) (hw_cY b)
          have hno : b ∉ E_out := fun ho => by
            simp only [E_out, Finset.mem_filter, Finset.mem_univ, true_and] at ho
            rcases h with ⟨u, hu, _, _, huX, _⟩ | ⟨u, hu, _, _, huY, _⟩
            · exact Finset.disjoint_left.mp ho hu (Finset.mem_union_left _ huX)
            · exact Finset.disjoint_left.mp ho hu (Finset.mem_union_right _ huY)
          simp [w0, hwb, hno]
        · simp only [E_out, Finset.mem_filter, Finset.mem_univ, true_and] at h
          simp [w0, show b ∈ E_out from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hw_out b h]]
      refine Finset.sum_congr rfl fun b hb => by rw [← hdiff' b hb]
    have hop : OpNormLe (β • ham V t w - β • ham V t w0) (2 * β * |t| * ∑ b ∈ E_int, w b) := by
      rw [hdiff_eq]
      have hs := OpNormLe.sum E_int (fun b => (β * w b) • bondOp (N := N) t b)
        (fun b => |β * w b| * (2 * |t|))
        (fun b _ => (opNormLe_bondOp (N := N) hL t b).real_smul (β * w b))
      convert hs using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [abs_of_nonneg (mul_nonneg hβ.le (hw_range b).1)]; ring
    have hw_h : (β • ham V t w).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star β = β from rfl, (ham_isHermitian hV t w).eq]
    have hw0_h : (β • ham V t w0).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star β = β from rfl, (ham_isHermitian hV t w0).eq]
    have hweyl := trace_exp_neg_le_of_opNormLe hw_h hw0_h hop
    rw [show -(β • ham V t w) = (-β) • ham V t w by simp [neg_smul],
        show -(β • ham V t w0) = (-β) • ham V t w0 by simp [neg_smul]] at hweyl
    exact le_trans hweyl (mul_le_mul_of_nonneg_left hA0_le (Real.exp_pos _).le)
  -- Bound 2: compare to A₁ (E_out and E_int turned on, E_bnd off)
  let w1 : Bond L → ℝ := fun b => if b ∈ E_bnd then 0 else 1
  have hA1_le : (Matrix.trace (NormedSpace.exp ((-β) • ham V t w1))).re ≤
      (Matrix.trace (NormedSpace.exp ((-β) • ham V t (fun _ => 1)))).re := by
    have hA1_h : ((-β) • ham V t w1).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star (-β) = -β from rfl, (ham_isHermitian hV t w1).eq]
    have hB_eq : (-β) • ham V t (fun _ => 1) = (-β) • ham V t w1 +
        (-β) • ∑ b ∈ E_bnd, bondOp t b := by
      rw [← smul_add]; congr 1
      simp only [ham, add_assoc]; congr 1
      rw [show ∑ b : Bond L, (1 : ℝ) • bondOp t b =
          ∑ b ∈ E_bnd, bondOp t b + ∑ b ∈ Finset.univ.filter (· ∉ E_bnd), bondOp t b by
        simpa using (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E_bnd) (bondOp t)).symm]
      rw [add_comm]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => by simp [w1]
    have hB_h : ((-β) • ∑ b ∈ E_bnd, bondOp (N := N) t b).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star (-β) = -β from rfl, Matrix.conjTranspose_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => (bondOp_isHermitian t b).eq
    have hcomm_set : ∀ (Z : Finset (Site L)), (Z = X ∨ Z = Y) →
        Commute (ham V t w1) (subsetParity Z) := fun Z hZ => by
      refine (commute_subsetParity_of_commute_charge (commute_subsetCharge_of_conserves hVc Z)).add_left ?_
      refine Commute.sum_left _ _ _ fun b' _ => ?_
      by_cases hb' : b' ∈ E_bnd
      · simp [w1, hb']
      · simp only [w1, if_neg hb', one_smul]
        have hnc : ¬ crosses Z b' := fun hc => hb' (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hZ.elim (fun h => Or.inl (h ▸ hc)) (fun h => Or.inr (h ▸ hc))⟩)
        exact commute_subsetParity_of_commute_charge
          (bondOp_commute_subsetCharge_of_not_crosses (N := N) t b' Z hnc).symm
    have htr0 : (Matrix.trace (((-β) • ∑ b ∈ E_bnd, bondOp t b) *
        NormedSpace.exp ((-β) • ham V t w1))).re = 0 := by
      rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
      suffices h : ∑ b ∈ E_bnd,
          Matrix.trace (bondOp t b * NormedSpace.exp ((-β) • ham V t w1)) = 0 by
        rw [h, smul_zero, Complex.zero_re]
      refine Finset.sum_eq_zero fun b hb => ?_
      simp only [E_bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with hX | hY
      · exact trace_bondOp_exp_eq_zero_of_parity (ham_isHermitian hV t w1) (hcomm_set X (Or.inl rfl)) hX β
      · exact trace_bondOp_exp_eq_zero_of_parity (ham_isHermitian hV t w1) (hcomm_set Y (Or.inr rfl)) hY β
    have hpb := peierls_bogoliubov hA1_h hB_h
    rw [htr0, zero_div, Real.exp_zero, mul_one, ← hB_eq] at hpb
    exact hpb
  have hbound2 : (Matrix.trace (NormedSpace.exp ((-β) • ham V t w))).re ≤
      Real.exp (2 * β * |t| * ∑ b ∈ E_int, (1 - w b)) *
        (Matrix.trace (NormedSpace.exp ((-β) • ham V t (fun _ => 1)))).re := by
    have hdiff_eq : β • ham V t w - β • ham V t w1 =
        ∑ b ∈ E_int, (β * (w b - 1)) • bondOp t b := by
      rw [← smul_sub]
      simp only [ham, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul, Finset.smul_sum, smul_smul]
      have heq_sum : (∑ b : Bond L, (β * (w b - w1 b)) • bondOp (N := N) t b) =
          ∑ b ∈ E_int, (β * (w b - w1 b)) • bondOp (N := N) t b := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        rcases hcover b with h | h | h
        · exact absurd h hb
        · simp only [E_bnd, Finset.mem_filter, Finset.mem_univ, true_and] at h
          simp [w1, show b ∈ E_bnd from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
            h.elim (hw_cX b) (hw_cY b)]
        · have hnb : b ∉ E_bnd := fun hbnd => by
            simp only [E_out, Finset.mem_filter, Finset.mem_univ, true_and] at h
            simp only [E_bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hbnd
            rcases hbnd with ⟨u, hu, _, _, huX, _⟩ | ⟨u, hu, _, _, huY, _⟩
            · exact Finset.disjoint_left.mp h hu (Finset.mem_union_left _ huX)
            · exact Finset.disjoint_left.mp h hu (Finset.mem_union_right _ huY)
          simp only [E_out, Finset.mem_filter, Finset.mem_univ, true_and] at h
          simp [w1, hnb, hw_out b h]
      rw [heq_sum]
      refine Finset.sum_congr rfl fun b hb => by
        have hnb : b ∉ E_bnd := Finset.disjoint_left.mp hdisj_int_bnd hb
        simp [w1, hnb]
    have hop : OpNormLe (β • ham V t w - β • ham V t w1) (2 * β * |t| * ∑ b ∈ E_int, (1 - w b)) := by
      rw [hdiff_eq]
      have hs := OpNormLe.sum E_int (fun b => (β * (w b - 1)) • bondOp (N := N) t b)
        (fun b => |β * (w b - 1)| * (2 * |t|))
        (fun b _ => (opNormLe_bondOp (N := N) hL t b).real_smul (β * (w b - 1)))
      convert hs using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1w : 0 ≤ 1 - w b := by linarith [(hw_range b).2]
      rw [show β * (w b - 1) = -(β * (1 - w b)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hβ.le h1w)]; ring
    have hw_h : (β • ham V t w).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star β = β from rfl, (ham_isHermitian hV t w).eq]
    have hw1_h : (β • ham V t w1).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star β = β from rfl, (ham_isHermitian hV t w1).eq]
    have hweyl := trace_exp_neg_le_of_opNormLe hw_h hw1_h hop
    rw [show -(β • ham V t w) = (-β) • ham V t w by simp [neg_smul],
        show -(β • ham V t w1) = (-β) • ham V t w1 by simp [neg_smul]] at hweyl
    exact le_trans hweyl (mul_le_mul_of_nonneg_left hA1_le (Real.exp_pos _).le)
  -- Take minimum of ∑ w and ∑ (1 - w)
  have hsum_eq : ∑ b ∈ E_int, w b + ∑ b ∈ E_int, (1 - w b) = (E_int.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp
  have hmin : min (∑ b ∈ E_int, w b) (∑ b ∈ E_int, (1 - w b)) ≤ (3 / 2 : ℝ) * ((X.card + Y.card : ℕ) : ℝ) := by
    have hc : (E_int.card : ℝ) ≤ 3 * ((X.card + Y.card : ℕ) : ℝ) := by exact_mod_cast hEint_card
    rcases le_total (∑ b ∈ E_int, w b) (∑ b ∈ E_int, (1 - w b)) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have hZnn : 0 ≤ (Matrix.trace (NormedSpace.exp ((-β) • ham V t (fun _ => 1)))).re := by
    have hH1 : (β • ham V t (fun _ => 1)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, show star β = β from rfl, (ham_isHermitian hV t _).eq]
    rw [show (-β) • ham V t (fun _ => 1) = -(β • ham V t (fun _ => 1)) by simp [neg_smul]]
    exact (trace_exp_neg_pos hH1).le
  rcases le_total (∑ b ∈ E_int, w b) (∑ b ∈ E_int, (1 - w b)) with hle | hle
  · refine le_trans hbound1 (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZnn)
    have : ∑ b ∈ E_int, w b ≤ (3 / 2 : ℝ) * ((X.card + Y.card : ℕ) : ℝ) := by
      rwa [min_eq_left hle] at hmin
    nlinarith [mul_nonneg hβ.le (abs_nonneg t)]
  · refine le_trans hbound2 (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZnn)
    have : ∑ b ∈ E_int, (1 - w b) ≤ (3 / 2 : ℝ) * ((X.card + Y.card : ℕ) : ℝ) := by
      rwa [min_eq_right hle] at hmin
    nlinarith [mul_nonneg hβ.le (abs_nonneg t)]

end Fermions

/-! ## Section 5: Stopping-Tree Expansion and Brydges–Kennedy Identity -/

section StoppingTree

variable {L N : ℕ} [NeZero L]

def verts (R : Finset (Site L)) (seq : List (Bond L)) : Finset (Site L) :=
  seq.foldl (fun S b => S ∪ bondEndpoints b) R

lemma verts_cons (R : Finset (Site L)) (b : Bond L) (rest : List (Bond L)) :
    verts R (b :: rest) = verts (R ∪ bondEndpoints b) rest := rfl

lemma verts_append_singleton (R : Finset (Site L)) (seq : List (Bond L)) (b : Bond L) :
    verts R (seq ++ [b]) = verts R seq ∪ bondEndpoints b := by
  simp [verts, List.foldl_append]

lemma verts_subset_verts (R : Finset (Site L)) (seq : List (Bond L)) :
    R ⊆ verts R seq := by
  induction seq generalizing R with
  | nil => exact Finset.Subset.refl R
  | cons b rest ih =>
    exact Finset.Subset.trans Finset.subset_union_left (ih (R ∪ bondEndpoints b))

lemma verts_take_subset (R : Finset (Site L)) (seq : List (Bond L)) (j : ℕ) :
    verts R (seq.take j) ⊆ verts R seq := by
  have h : seq = seq.take j ++ seq.drop j := (List.take_append_drop j seq).symm
  conv_rhs => rw [h]
  simp only [verts, List.foldl_append]
  exact verts_subset_verts _ _

lemma bondEndpoints_subset_verts (R : Finset (Site L)) (seq : List (Bond L))
    {b : Bond L} (hb : b ∈ seq) : bondEndpoints b ⊆ verts R seq := by
  induction seq generalizing R with
  | nil => cases hb
  | cons c rest ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Finset.Subset.trans Finset.subset_union_right (verts_subset_verts _ _)
    · exact ih _ hb

def IsValidOrder (R : Finset (Site L)) (T : Finset (Bond L)) : List (Bond L) → Prop
  | [] => T = ∅
  | b :: rest => b ∈ T ∧ crosses R b ∧ IsValidOrder (R ∪ bondEndpoints b) (T.erase b) rest

def IsTreeExt (R : Finset (Site L)) (T : Finset (Bond L)) : Prop :=
  ∃ seq : List (Bond L), IsValidOrder R T seq

lemma IsValidOrder.mem_T_of_mem {R : Finset (Site L)} {T : Finset (Bond L)} {seq : List (Bond L)}
    (h : IsValidOrder R T seq) {x : Bond L} (hx : x ∈ seq) : x ∈ T := by
  induction seq generalizing R T with
  | nil => cases hx
  | cons c cs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact Finset.mem_of_mem_erase (ih h.2.2 hx)

lemma IsValidOrder.nodup {R : Finset (Site L)} {T : Finset (Bond L)} {seq : List (Bond L)}
    (h : IsValidOrder R T seq) : seq.Nodup := by
  induction seq generalizing R T with
  | nil => exact List.nodup_nil
  | cons b rest ih =>
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih h.2.2⟩
    exact (Finset.notMem_erase b T) (h.2.2.mem_T_of_mem hmem)

lemma IsValidOrder.toFinset_eq {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq) : seq.toFinset = T := by
  induction seq generalizing R T with
  | nil => simp [IsValidOrder] at h; simp [h]
  | cons b rest ih =>
    simp only [List.toFinset_cons, ih h.2.2, Finset.insert_erase h.1]

lemma IsValidOrder.length_eq_card {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq) : seq.length = T.card := by
  rw [← List.toFinset_card_of_nodup h.nodup, h.toFinset_eq]

lemma crosses_card_union_eq_succ (hL : 3 ≤ L) {R : Finset (Site L)} {b : Bond L}
    (hc : crosses R b) : (R ∪ bondEndpoints b).card = R.card + 1 := by
  obtain ⟨u, hu, v, hv, huR, hvR⟩ := hc
  have hne : u ≠ v := fun h => hvR (h ▸ huR)
  have hpair : bondEndpoints b = {u, v} := by
    have hsub : {u, v} ⊆ bondEndpoints b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [bondEndpoints_card hL b, Finset.card_pair hne])).symm
  rw [hpair]
  have heq : R ∪ {u, v} = insert v R := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx => hx.elim Or.inr (fun hy => hy.elim (fun h => Or.inr (h ▸ huR)) Or.inl),
      fun hx => hx.elim (fun h => Or.inr (Or.inr h)) Or.inl⟩
  rw [heq, Finset.card_insert_of_notMem hvR]

lemma IsValidOrder.verts_card (hL : 3 ≤ L) {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq) :
    (verts R seq).card = R.card + T.card := by
  induction seq generalizing R T with
  | nil => simp [IsValidOrder] at h; simp [verts, h]
  | cons b rest ih =>
    rw [verts_cons, ih h.2.2, crosses_card_union_eq_succ hL h.2.1, Finset.card_erase_of_mem h.1]
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨b, h.1⟩
    omega

lemma IsValidOrder.append_singleton {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq) {b : Bond L}
    (hcr : crosses (verts R seq) b) :
    IsValidOrder R (insert b T) (seq ++ [b]) := by
  induction seq generalizing R T with
  | nil =>
    rw [h]
    exact ⟨Finset.mem_singleton_self b, hcr, by simp [IsValidOrder]⟩
  | cons c rest ih =>
    have hne : b ≠ c := by
      rintro rfl
      have hsub := bondEndpoints_subset_verts R (b :: rest) List.mem_cons_self
      obtain ⟨_, _, v, hv, _, hv'⟩ := hcr
      exact hv' (hsub hv)
    refine ⟨Finset.mem_insert_of_mem h.1, h.2.1, ?_⟩
    rw [Finset.erase_insert_of_ne hne]
    exact ih h.2.2 hcr

lemma IsValidOrder.not_mem_of_crosses {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq) {b : Bond L}
    (hcr : crosses (verts R seq) b) : b ∉ seq := by
  intro hm
  obtain ⟨_, _, v, hv, _, hv'⟩ := hcr
  exact hv' (bondEndpoints_subset_verts R seq hm hv)

lemma crosses_front_isValidOrder (hL : 3 ≤ L)
    {R : Finset (Site L)} {T : Finset (Bond L)} {seq : List (Bond L)}
    (h : IsValidOrder R T seq) {b : Bond L} (hbT : b ∈ T) (hcr : crosses R b) :
    IsTreeExt (R ∪ bondEndpoints b) (T.erase b) := by
  induction seq generalizing R T with
  | nil => simp [IsValidOrder] at h; subst h; simp at hbT
  | cons c rest ih =>
    rcases h with ⟨hcT, hcrc, hrest⟩
    by_cases hbc : b = c
    · subst hbc; exact ⟨rest, hrest⟩
    · have hb_er : b ∈ T.erase c := Finset.mem_erase.mpr ⟨hbc, hbT⟩
      obtain ⟨u, hu, v, hv, huR, hvR⟩ := hcr
      obtain ⟨u', hu', v', hv', hu'R, hv'R⟩ := hcrc
      have hpair_b : bondEndpoints b = {u, v} := by
        have hs : {u, v} ⊆ bondEndpoints b := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hs
          (by rw [bondEndpoints_card hL b, Finset.card_pair (fun h => hvR (by rwa [← h]))])).symm
      have hpair_c : bondEndpoints c = {u', v'} := by
        have hs : {u', v'} ⊆ bondEndpoints c := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hs
          (by rw [bondEndpoints_card hL c, Finset.card_pair (fun h => hv'R (by rwa [← h]))])).symm
      have hR_b : R ∪ bondEndpoints b = insert v R := by
        rw [hpair_b]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx => hx.elim Or.inr (fun hy => hy.elim (fun h => Or.inr (h ▸ huR)) Or.inl),
          fun hx => hx.elim (fun h => Or.inr (Or.inr h)) Or.inl⟩
      have hR_c : R ∪ bondEndpoints c = insert v' R := by
        rw [hpair_c]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx => hx.elim Or.inr (fun hy => hy.elim (fun h => Or.inr (h ▸ hu'R)) Or.inl),
          fun hx => hx.elim (fun h => Or.inr (Or.inr h)) Or.inl⟩
      have hvv' : v ≠ v' := by
        intro heq; subst heq
        have hb_sub : bondEndpoints b ⊆ R ∪ bondEndpoints c := by
          rw [hpair_b, hR_c]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_insert_of_mem huR
          · exact Finset.mem_insert_self _ R
        have hb_in_rest : b ∈ rest := by rw [← List.mem_toFinset, hrest.toFinset_eq]; exact hb_er
        have hno_sub : ∀ {R' : Finset (Site L)} {T' : Finset (Bond L)} {s : List (Bond L)},
            IsValidOrder R' T' s → ∀ e ∈ s, ¬ bondEndpoints e ⊆ R' := by
          intro R' T' s hs
          induction s generalizing R' T' with
          | nil => intro _ he; cases he
          | cons d ds ihs =>
            intro e he hsub; simp only [List.mem_cons] at he
            rcases he with rfl | he
            · obtain ⟨_, _, y, hy, _, hyR'⟩ := hs.2.1; exact hyR' (hsub hy)
            · exact ihs hs.2.2 e he (Finset.Subset.trans hsub Finset.subset_union_left)
        exact hno_sub hrest b hb_in_rest hb_sub
      have hcr_b' : crosses (R ∪ bondEndpoints c) b :=
        ⟨u, hu, v, hv, Finset.mem_union_left _ huR, by rw [hR_c]; simp [hvv', hvR]⟩
      have hcr_c' : crosses (R ∪ bondEndpoints b) c :=
        ⟨u', hu', v', hv', Finset.mem_union_left _ hu'R, by rw [hR_b]; simp [hvv'.symm, hv'R]⟩
      obtain ⟨seq', hseq'⟩ := ih hrest hb_er hcr_b'
      refine ⟨c :: seq', Finset.mem_erase.mpr ⟨Ne.symm hbc, hcT⟩, hcr_c', ?_⟩
      have hunion_eq : (R ∪ bondEndpoints b) ∪ bondEndpoints c =
          (R ∪ bondEndpoints c) ∪ bondEndpoints b := by
        ext x; simp [or_comm, or_left_comm, or_assoc]
      have her_eq : (T.erase b).erase c = (T.erase c).erase b := by
        ext x; simp [and_comm, and_left_comm, and_assoc]
      rw [hunion_eq, her_eq]; exact hseq'

noncomputable def seqWeight (R : Finset (Site L)) : List (Bond L) → ℝ
  | [] => 1
  | b :: rest =>
      (1 : ℝ) / (((rest.filter fun e => decide (crosses R e)).length : ℝ) + 1) *
        seqWeight (R ∪ bondEndpoints b) rest

lemma seqWeight_nonneg (R : Finset (Site L)) (seq : List (Bond L)) :
    0 ≤ seqWeight R seq := by
  induction seq generalizing R with
  | nil => simp [seqWeight]
  | cons b rest ih =>
    simp only [seqWeight]
    exact mul_nonneg (by positivity) (ih _)

lemma sum_seqWeight_eq_one (hL : 3 ≤ L) :
    ∀ k : ℕ, ∀ (R : Finset (Site L)) (T : Finset (Bond L)),
      T.card = k → IsTreeExt R T →
      letI := Classical.decPred fun v : List.Vector (Bond L) k => IsValidOrder R T v.toList
      ∑ v ∈ (Finset.univ : Finset (List.Vector (Bond L) k)).filter
          (fun v => IsValidOrder R T v.toList),
        seqWeight R v.toList = 1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro R T hcard _
    have hTe : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hTe
    have hfilt : (Finset.univ : Finset (List.Vector (Bond L) 0)).filter
        (fun v => IsValidOrder R ∅ v.toList) = {List.Vector.nil} := by
      ext v; cases v using List.Vector.casesOn; simp [IsValidOrder]
    rw [hfilt]; simp [seqWeight]
  | succ k ih =>
    intro R T hcard hT
    set B : Finset (Bond L) := T.filter (crosses R)
    have hBne : B.Nonempty := by
      obtain ⟨seq, hseq⟩ := hT
      cases seq with
      | nil => simp [IsValidOrder] at hseq; subst hseq; simp at hcard
      | cons b rest => exact ⟨b, Finset.mem_filter.mpr ⟨hseq.1, hseq.2.1⟩⟩
    have hBpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hBne
    have hpart :
        ∑ v ∈ (Finset.univ : Finset (List.Vector (Bond L) (k + 1))).filter
            (fun v => IsValidOrder R T v.toList),
          seqWeight R v.toList =
        ∑ b ∈ B,
          ∑ w ∈ (Finset.univ : Finset (List.Vector (Bond L) k)).filter
              (fun w => IsValidOrder (R ∪ bondEndpoints b) (T.erase b) w.toList),
            (1 : ℝ) / (B.card : ℝ) * seqWeight (R ∪ bondEndpoints b) w.toList := by
      have hsig := Finset.sum_sigma B (fun b => (Finset.univ : Finset (List.Vector (Bond L) k)).filter (fun w => IsValidOrder (R ∪ bondEndpoints b) (T.erase b) w.toList)) (fun p => (1 : ℝ) / (B.card : ℝ) * seqWeight (R ∪ bondEndpoints p.1) p.2.toList)
      rw [← hsig]
      refine Finset.sum_bij
        (fun v _ => ⟨v.head, v.tail⟩)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          cases v using List.Vector.casesOn with
          | cons b w =>
            simp only [List.Vector.toList_cons, IsValidOrder] at hv
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
              List.Vector.head_cons, List.Vector.tail_cons, B]
            exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩)
        (fun v₁ _ v₂ _ heq => by
          simp only [Sigma.mk.inj_iff] at heq
          cases v₁ using List.Vector.casesOn with
          | cons b₁ w₁ =>
            cases v₂ using List.Vector.casesOn with
            | cons b₂ w₂ =>
              simp only [List.Vector.head_cons, List.Vector.tail_cons] at heq
              rcases heq with ⟨rfl, hw⟩
              have hw' : w₁ = w₂ := eq_of_heq hw
              subst hw'; rfl)
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, B] at hp
          exact ⟨List.Vector.cons p.1 p.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1, hp.1.2, hp.2⟩, by simp⟩)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          cases v using List.Vector.casesOn with
          | cons b w =>
            simp only [List.Vector.toList_cons, IsValidOrder] at hv
            simp only [List.Vector.head_cons, List.Vector.tail_cons, List.Vector.toList_cons,
              seqWeight]
            congr 1; congr 1; congr 1
            have hndf : (w.toList.filter fun e => decide (crosses R e)).Nodup :=
              hv.2.2.nodup.filter _
            have hlen : (w.toList.filter fun e => decide (crosses R e)).length =
                ((T.erase b).filter (crosses R)).card := by
              rw [← List.toFinset_card_of_nodup hndf, List.toFinset_filter, hv.2.2.toFinset_eq]
              congr 1
            have hBcard : ((T.erase b).filter (crosses R)).card + 1 = B.card := by
              have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hv.1, hv.2.1⟩
              have heq : (T.erase b).filter (crosses R) = B.erase b := by
                ext e; simp [B, and_comm, and_left_comm]
              rw [heq, Finset.card_erase_of_mem hbB]
              exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hbB⟩)
            exact_mod_cast (by rw [hlen, hBcard] :
              (w.toList.filter fun e => decide (crosses R e)).length + 1 = B.card))
    rw [hpart]
    calc ∑ b ∈ B, ∑ w ∈ (Finset.univ : Finset (List.Vector (Bond L) k)).filter
            (fun w => IsValidOrder (R ∪ bondEndpoints b) (T.erase b) w.toList),
          (1 : ℝ) / (B.card : ℝ) * seqWeight (R ∪ bondEndpoints b) w.toList
        = ∑ b ∈ B, (1 : ℝ) / (B.card : ℝ) *
            ∑ w ∈ (Finset.univ : Finset (List.Vector (Bond L) k)).filter
              (fun w => IsValidOrder (R ∪ bondEndpoints b) (T.erase b) w.toList),
            seqWeight (R ∪ bondEndpoints b) w.toList :=
          Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
      _ = ∑ b ∈ B, (1 : ℝ) / (B.card : ℝ) * 1 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          congr 1
          simp only [B, Finset.mem_filter] at hb
          exact ih (R ∪ bondEndpoints b) (T.erase b)
            (by rw [Finset.card_erase_of_mem hb.1, hcard]; omega)
            (crosses_front_isValidOrder hL hT.choose_spec hb.1 hb.2)
      _ = 1 := by simp only [mul_one, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hBpos.ne']

/-- Interpolation weight for active cluster growth sequence `seq`. -/
def activeW (base : Finset (Site L)) (baseW : Bond L → ℝ) (R : Finset (Site L))
    (seq : List (Bond L)) (s : Fin seq.length → ℝ) (b : Bond L) : ℝ :=
  baseW b * ∏ j : Fin seq.length, if crosses (verts R (seq.take j.val)) b then s j else 1

def stoppedW (base : Finset (Site L)) (baseW : Bond L → ℝ) (R : Finset (Site L))
    (seq : List (Bond L)) (s : Fin seq.length → ℝ) (b : Bond L) : ℝ :=
  if crosses (verts R seq) b then 0 else activeW base baseW R seq s b

def seqMono (R : Finset (Site L)) (seq : List (Bond L)) (s : Fin seq.length → ℝ) : ℝ :=
  ∏ j : Fin seq.length,
    s j ^ ((seq.drop (j.val + 1)).filter fun e => decide (crosses (verts R (seq.take j.val)) e)).length

lemma seqMono_nonneg (R : Finset (Site L)) (seq : List (Bond L))
    {s : Fin seq.length → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) : 0 ≤ seqMono R seq s :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hs i).1 _

lemma continuous_seqMono (R : Finset (Site L)) (seq : List (Bond L)) :
    Continuous (seqMono R seq) :=
  continuous_finset_prod _ fun i _ => (continuous_apply i).pow _

lemma continuous_activeW (base : Finset (Site L)) (baseW : Bond L → ℝ) (R : Finset (Site L))
    (seq : List (Bond L)) (b : Bond L) :
    Continuous (fun s : Fin seq.length → ℝ => activeW base baseW R seq s b) :=
  continuous_const.mul (continuous_finset_prod _ fun i _ => by
    by_cases h : crosses (verts R (seq.take i.val)) b
    · simpa [h] using continuous_apply i
    · simpa [h] using continuous_const)

lemma continuous_stoppedW (base : Finset (Site L)) (baseW : Bond L → ℝ) (R : Finset (Site L))
    (seq : List (Bond L)) (b : Bond L) :
    Continuous (fun s : Fin seq.length → ℝ => stoppedW base baseW R seq s b) := by
  by_cases h : crosses (verts R seq) b
  · simpa [stoppedW, h] using continuous_const
  · simpa [stoppedW, h] using continuous_activeW base baseW R seq b

lemma finset_prod_le_one_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma activeW_range {base : Finset (Site L)} {baseW : Bond L → ℝ}
    (hbw : ∀ b, 0 ≤ baseW b ∧ baseW b ≤ 1)
    (R : Finset (Site L)) (seq : List (Bond L))
    {s : Fin seq.length → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (b : Bond L) :
    0 ≤ activeW base baseW R seq s b ∧ activeW base baseW R seq s b ≤ 1 := by
  refine ⟨mul_nonneg (hbw b).1 (Finset.prod_nonneg fun i _ => by split_ifs <;> [exact (hs i).1; exact zero_le_one]), ?_⟩
  have hple : (∏ j : Fin seq.length, if crosses (verts R (seq.take j.val)) b then s j else 1) ≤ 1 :=
    finset_prod_le_one_real _ _
      (fun i _ => by split_ifs <;> [exact (hs i).1; exact zero_le_one])
      (fun i _ => by split_ifs <;> [exact (hs i).2; exact le_rfl])
  calc baseW b * _ ≤ 1 * 1 := mul_le_mul (hbw b).2 hple
        (Finset.prod_nonneg fun i _ => by split_ifs <;> [exact (hs i).1; exact zero_le_one]) zero_le_one
    _ = 1 := one_mul 1

lemma stoppedW_range {base : Finset (Site L)} {baseW : Bond L → ℝ}
    (hbw : ∀ b, 0 ≤ baseW b ∧ baseW b ≤ 1)
    (R : Finset (Site L)) (seq : List (Bond L))
    {s : Fin seq.length → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (b : Bond L) :
    0 ≤ stoppedW base baseW R seq s b ∧ stoppedW base baseW R seq s b ≤ 1 := by
  unfold stoppedW; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact activeW_range hbw R seq hs b

lemma activeW_of_disjoint {base : Finset (Site L)} {baseW : Bond L → ℝ}
    (hbw_out : ∀ b, Disjoint (bondEndpoints b) base → baseW b = 1)
    (R : Finset (Site L)) (seq : List (Bond L)) (s : Fin seq.length → ℝ)
    {b : Bond L} (hd : Disjoint (bondEndpoints b) (base ∪ verts R seq)) :
    activeW base baseW R seq s b = 1 := by
  have hd_base : Disjoint (bondEndpoints b) base :=
    Disjoint.mono_right Finset.subset_union_left hd
  have hd_X : Disjoint (bondEndpoints b) (verts R seq) :=
    Disjoint.mono_right Finset.subset_union_right hd
  simp only [activeW, hbw_out b hd_base, one_mul]
  refine Finset.prod_eq_one fun j _ => ?_
  have hnc : ¬ crosses (verts R (seq.take j.val)) b := by
    rintro ⟨u, hu, _, _, huX, _⟩
    exact Finset.disjoint_left.mp hd_X hu (verts_take_subset R seq j.val huX)
  simp [hnc]

lemma activeW_of_crosses_base {base : Finset (Site L)} {baseW : Bond L → ℝ}
    (hbw_c : ∀ b, crosses base b → baseW b = 0)
    (R : Finset (Site L)) (seq : List (Bond L)) (s : Fin seq.length → ℝ)
    {b : Bond L} (hc : crosses base b) :
    activeW base baseW R seq s b = 0 := by
  simp [activeW, hbw_c b hc]

lemma activeW_append_snoc (base : Finset (Site L)) (baseW : Bond L → ℝ) (R : Finset (Site L))
    (seq : List (Bond L)) (b_new b : Bond L) (s : Fin seq.length → ℝ) (u : ℝ) :
    activeW base baseW R (seq ++ [b_new])
      (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b_new]).length = seq.length + 1))) b =
    stoppedW base baseW R seq s b +
      u * (if crosses (verts R seq) b then activeW base baseW R seq s b else 0) := by
  unfold activeW stoppedW
  have hlen : (seq ++ [b_new]).length = seq.length + 1 := by simp
  have hprod :
      (∏ j : Fin (seq ++ [b_new]).length,
        if crosses (verts R ((seq ++ [b_new]).take j.val)) b then
          Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b_new]).length = seq.length + 1)) else 1) =
      (∏ j : Fin seq.length, if crosses (verts R (seq.take j.val)) b then s j else 1) *
        (if crosses (verts R seq) b then u else 1) := by
    rw [← (finCongr hlen.symm).prod_comp]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have htake : (seq ++ [b_new]).take j.val = seq.take j.val :=
        List.take_append_of_le_length j.isLt.le
      simp [htake, Fin.snoc_castSucc]
    · simp [List.take_append_of_le_length (le_refl seq.length), Fin.snoc_last]
  rw [hprod]
  by_cases hcr : crosses (verts R seq) b
  · simp [hcr]; ring
  · simp [hcr, activeW]

lemma seqMono_append_mul {base : Finset (Site L)} {baseW : Bond L → ℝ}
    (hbw_out : ∀ b, Disjoint (bondEndpoints b) base → baseW b = 1)
    (R : Finset (Site L)) (seq : List (Bond L)) (b : Bond L)
    (hd : Disjoint (bondEndpoints b) base)
    (s : Fin seq.length → ℝ) (u : ℝ) :
    seqMono R seq s * activeW base baseW R seq s b =
      seqMono R (seq ++ [b]) (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))) := by
  unfold seqMono activeW
  rw [hbw_out b hd, one_mul]
  have hlen : (seq ++ [b]).length = seq.length + 1 := by simp
  rw [← (finCongr hlen.symm).prod_comp, Fin.prod_univ_castSucc]
  have hlast_one : (Fin.snoc (α := fun _ => ℝ) s u
      ((finCongr hlen.symm (Fin.last seq.length)).cast hlen)) ^
      (((seq ++ [b]).drop ((finCongr hlen.symm (Fin.last seq.length)).val + 1)).filter
        fun e => decide (crosses (verts R ((seq ++ [b]).take (finCongr hlen.symm (Fin.last seq.length)).val)) e)).length = 1 := by
    have hd : (seq ++ [b]).drop ((finCongr hlen.symm (Fin.last seq.length)).val + 1) = [] :=
      List.drop_eq_nil_of_le (by simp [finCongr_apply])
    rw [hd]; simp
  rw [hlast_one, mul_one]
  have hpm :
      (∏ j : Fin seq.length, s j ^ ((seq.drop (j.val + 1)).filter
          fun e => decide (crosses (verts R (seq.take j.val)) e)).length) *
        (∏ j : Fin seq.length, if crosses (verts R (seq.take j.val)) b then s j else 1) =
      ∏ j : Fin seq.length,
        (s j ^ ((seq.drop (j.val + 1)).filter
            fun e => decide (crosses (verts R (seq.take j.val)) e)).length) *
          (if crosses (verts R (seq.take j.val)) b then s j else 1) :=
    (Finset.prod_mul_distrib (M := ℝ)).symm
  rw [hpm]
  apply Finset.prod_congr rfl
  intro j _
  have htake : (seq ++ [b]).take j.val = seq.take j.val :=
    List.take_append_of_le_length j.isLt.le
  have hdrop : (seq ++ [b]).drop (j.val + 1) = seq.drop (j.val + 1) ++ [b] :=
    List.drop_append_of_le_length j.isLt
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc, htake, hdrop,
    Fin.snoc_castSucc, List.filter_append, List.length_append]
  by_cases hcr : crosses (verts R (seq.take j.val)) b
  · simp [hcr, pow_succ]
  · simp [hcr]

lemma iterInt_seqMono (R : Finset (Site L)) :
    ∀ (seq : List (Bond L)), iterInt seq.length (seqMono R seq) = seqWeight R seq
  | [] => by simp [iterInt, seqMono, seqWeight]
  | b :: rest => by
      have hrew : seqMono R (b :: rest) = fun s : Fin (rest.length + 1) → ℝ =>
          ∏ j : Fin (rest.length + 1), s j ^
            (((b :: rest).drop (j.val + 1)).filter
              fun e => decide (crosses (verts R ((b :: rest).take j.val)) e)).length := rfl
      have hgoal : iterInt (rest.length + 1) (seqMono R (b :: rest)) =
          ∏ j : Fin (rest.length + 1), (1 : ℝ) /
            ((((b :: rest).drop (j.val + 1)).filter
              fun e => decide (crosses (verts R ((b :: rest).take j.val)) e)).length + 1 : ℝ) :=
        iterInt_pow_prod (rest.length + 1) (fun j => (((b :: rest).drop (j.val + 1)).filter
          fun e => decide (crosses (verts R ((b :: rest).take j.val)) e)).length)
      change iterInt (rest.length + 1) (seqMono R (b :: rest)) = seqWeight R (b :: rest)
      rw [hgoal, Fin.prod_univ_succ]
      have hih := iterInt_seqMono (R ∪ bondEndpoints b) rest
      unfold seqMono at hih; rw [iterInt_pow_prod] at hih
      simp only [seqWeight, ← hih]
      refine congrArg₂ (· * ·)
        (congrArg (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ?_)
        (Finset.prod_congr rfl fun j _ =>
          congrArg (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ?_)
      · exact congrArg List.length (by
          rw [show ((b :: rest).drop ((0 : Fin (rest.length + 1)).val + 1)) = rest from rfl,
              show ((b :: rest).take ((0 : Fin (rest.length + 1)).val)) = [] from rfl]
          refine List.filter_congr fun e _ => decide_eq_decide.mpr ?_
          simp [verts])
      · exact congrArg List.length (by
          rw [show ((b :: rest).drop (j.succ.val + 1)) = rest.drop (j.val + 1) from rfl,
              show ((b :: rest).take j.succ.val) = b :: rest.take j.val from rfl]
          refine List.filter_congr fun e _ => decide_eq_decide.mpr ?_
          simp [verts_cons])

abbrev AllSeqs (L : ℕ) [NeZero L] := Σ k : Fin (Fintype.card (Site L)), List.Vector (Bond L) k.val

def IsStopExt (base : Finset (Site L)) (root : Site L) (stop : Finset (Site L) → Prop)
    (pref : List (Bond L)) (p : AllSeqs L) : Prop :=
  pref <+: p.2.toList ∧
    IsValidOrder {root} p.2.toList.toFinset p.2.toList ∧
    Disjoint (verts {root} p.2.toList) base ∧
    stop (verts {root} p.2.toList)

noncomputable def stopSum [DecidableEq (Bond L)]
    (base : Finset (Site L)) (root : Site L) (stop : Finset (Site L) → Prop)
    (α : ℝ) (leafB : List (Bond L) → ℝ) (pref : List (Bond L)) : ℝ :=
  letI := Classical.decPred (IsStopExt base root stop pref)
  ∑ p ∈ (Finset.univ : Finset (AllSeqs L)).filter (IsStopExt base root stop pref),
    α ^ (p.1.val - pref.length) * seqWeight {root} p.2.toList * leafB p.2.toList

/-- Core inductive stopping-tree expansion bound (used for both Cluster 1 and Cluster 2). -/
lemma expand_cluster [Nonempty (Sector L N)] (hL : 3 ≤ L)
    {V : Matrix (Sector L N) (Sector L N) ℂ} (hV : V.IsHermitian) (hVc : ConservesSiteCharge V)
    {t β : ℝ} (hβ : 0 < β)
    {A : Matrix (Sector L N) (Sector L N) ℂ} {q : Site L → ℤ}
    (hqA : ∀ X : Finset (Site L),
      subsetCharge X * A - A * subsetCharge X = ((∑ x ∈ X, q x : ℤ) : ℂ) • A)
    (base : Finset (Site L)) (baseW : Bond L → ℝ)
    (hbw_range : ∀ b, 0 ≤ baseW b ∧ baseW b ≤ 1)
    (hbw_cross : ∀ b, crosses base b → baseW b = 0)
    (hbw_out : ∀ b, Disjoint (bondEndpoints b) base → baseW b = 1)
    (root : Site L) (hroot : root ∉ base)
    (stop : Finset (Site L) → Prop)
    (hstop_q : ∀ X : Finset (Site L), Disjoint X base → root ∈ X → ¬ stop X → ∑ x ∈ X, q x ≠ 0)
    (leafB : List (Bond L) → ℝ)
    (hleafB_nn : ∀ seq, 0 ≤ leafB seq)
    (hleaf : ∀ (seq : List (Bond L))
        (ins : List (ℝ × ℝ × Matrix (Sector L N) (Sector L N) ℂ)),
        IsValidOrder {root} seq.toFinset seq →
        Disjoint (verts {root} seq) base →
        stop (verts {root} seq) →
        InsSorted 0 ins → InsNormLe ins →
        (∀ p ∈ ins, ∀ Y : Finset (Site L),
          Disjoint Y (base ∪ verts {root} seq) → Commute (subsetCharge Y) p.2.2) →
        (∀ s : Fin seq.length → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
          ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖ ≤
            insNormProd ins * leafB seq)) :
    ∀ (fuel : ℕ) (seq : List (Bond L))
      (ins : List (ℝ × ℝ × Matrix (Sector L N) (Sector L N) ℂ)),
      (Finset.univ \ (base ∪ verts {root} seq)).card ≤ fuel →
      IsValidOrder {root} seq.toFinset seq →
      Disjoint (verts {root} seq) base →
      InsSorted 0 ins → InsNormLe ins →
      (∀ p ∈ ins, ∀ Y : Finset (Site L),
        Disjoint Y base → (verts {root} seq ⊆ Y ∨ Disjoint Y (verts {root} seq)) →
        Commute (subsetCharge Y) p.2.2) →
      iterInt seq.length (fun s => seqMono {root} seq s *
          ‖Matrix.trace (A * toAux β (ham V t (activeW base baseW {root} seq s)) 0 ins)‖) ≤
        insNormProd ins * stopSum base root stop (2 * β * |t|) leafB seq := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro seq ins hfuel hvalid hdisj hs hn hcomm
    set X := verts {root} seq
    have hcov : base ∪ X = Finset.univ := by
      have hc0 : (Finset.univ \ (base ∪ X)).card = 0 := Nat.eq_zero_of_le_zero hfuel
      have he : Finset.univ \ (base ∪ X) = ∅ := Finset.card_eq_zero.mp hc0
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx; have : x ∈ Finset.univ \ (base ∪ X) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [he] at this; exact absurd this (Finset.notMem_empty x)
    have heq_w : ∀ s : Fin seq.length → ℝ,
        activeW base baseW {root} seq s = stoppedW base baseW {root} seq s := fun s => by
      ext b; unfold stoppedW; split_ifs with hcr
      ·
        obtain ⟨u, hu, v, hv, huX, hvX⟩ := hcr
        have hv_base : v ∈ base := by
          have : v ∈ base ∪ X := by rw [hcov]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp this).resolve_right hvX
        exact (activeW_of_crosses_base hbw_cross {root} seq s
          ⟨v, hv, u, hu, hv_base, Finset.disjoint_left.mp hdisj huX⟩)
      · rfl
    simp_rw [heq_w]
    by_cases hst : stop X
    · have hlen_lt : seq.length < Fintype.card (Site L) := by
        have hc := hvalid.verts_card hL
        have hlen := hvalid.length_eq_card
        have hle := Finset.card_le_univ (verts {root} seq)
        simp only [Finset.card_singleton] at hc
        omega
      let p0 : AllSeqs L := ⟨⟨seq.length, hlen_lt⟩, ⟨seq, rfl⟩⟩
      have hp0_mem : p0 ∈ (Finset.univ : Finset (AllSeqs L)).filter (IsStopExt base root stop seq) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.prefix_refl seq, hvalid, hdisj, hst⟩
      have hterm_le : iterInt seq.length (fun s => seqMono {root} seq s *
            ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖) ≤
          insNormProd ins * (seqWeight {root} seq * leafB seq) := by
        have h1 : iterInt seq.length (fun s => seqMono {root} seq s *
              ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖) ≤
            iterInt seq.length (fun s => seqMono {root} seq s * (insNormProd ins * leafB seq)) := by
          refine iterInt_mono seq.length
            ((continuous_seqMono {root} seq).mul (Continuous.norm (continuous_trace_mul A
              (continuous_toAux β (fun s => ham V t (stoppedW base baseW {root} seq s))
                (continuous_const.add (continuous_finsetSum _ fun b _ =>
                  (continuous_stoppedW base baseW {root} seq b).smul continuous_const)) 0 ins))))
            ((continuous_seqMono {root} seq).mul continuous_const)
            fun s hs_in => mul_le_mul_of_nonneg_left
              (hleaf seq ins hvalid hdisj hst hs hn
                (fun p hp Y hY => hcomm p hp Y (Disjoint.mono_right Finset.subset_union_left hY)
                  (Or.inr (Disjoint.mono_right Finset.subset_union_right hY))) s hs_in)
              (seqMono_nonneg {root} seq hs_in)
        calc iterInt seq.length (fun s => seqMono {root} seq s *
                ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖)
            ≤ iterInt seq.length (fun s => seqMono {root} seq s * (insNormProd ins * leafB seq)) := h1
          _ = iterInt seq.length (fun s => (insNormProd ins * leafB seq) * seqMono {root} seq s) := by
              congr 1; ext s; ring
          _ = insNormProd ins * (seqWeight {root} seq * leafB seq) := by
              rw [iterInt_const_mul, iterInt_seqMono]; ring
      refine le_trans hterm_le (mul_le_mul_of_nonneg_left ?_ (insNormProd_nonneg hn))
      have hsingle := Finset.single_le_sum
        (f := fun p : AllSeqs L => (2 * β * |t|) ^ (p.1.val - seq.length) *
          seqWeight {root} p.2.toList * leafB p.2.toList)
        (fun p _ => mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
          (seqWeight_nonneg _ _)) (hleafB_nn _))
        hp0_mem
      simpa [stopSum, p0, mul_assoc] using hsingle
    · have hrootX : root ∈ X := verts_subset_verts {root} seq (Finset.mem_singleton_self root)
      have hzero : ∀ s : Fin seq.length → ℝ,
          Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins) = 0 := fun s => by
        refine trace_eq_zero_of_charge_shift (Q := subsetCharge X)
          (q := ((∑ x ∈ X, q x : ℤ) : ℂ))
          (by exact_mod_cast hstop_q X hdisj hrootX hst)
          (hqA X) ?_
        refine commute_toAux β ?_ 0 ins (fun p hp => hcomm p hp X hdisj (Or.inl (Finset.Subset.refl X)))
        refine (commute_subsetCharge_of_conserves hVc X).symm.add_right ?_
        refine Commute.sum_right _ _ _ fun b _ => ?_
        by_cases hcr : crosses X b
        · dsimp only [stoppedW]; rw [if_pos hcr]; simp
        · exact (bondOp_commute_subsetCharge_of_not_crosses t b X hcr).smul_right _
      have hlhs0 : iterInt seq.length (fun s => seqMono {root} seq s *
            ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖) = 0 := by
        simp_rw [hzero, norm_zero, mul_zero]; exact iterInt_const seq.length 0
      rw [hlhs0]
      exact mul_nonneg (insNormProd_nonneg hn)
        (Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
          (seqWeight_nonneg _ _)) (hleafB_nn _))
  | succ fuel ih =>
    intro seq ins hfuel hvalid hdisj hs hn hcomm
    set X := verts {root} seq
    let bnd : Finset (Bond L) := Finset.univ.filter fun b =>
      Disjoint (bondEndpoints b) base ∧ crosses X b
    -- Apply FTC inside `iterInt`
    have hcont_act : Continuous (fun s : Fin seq.length → ℝ =>
        ham V t (activeW base baseW {root} seq s)) :=
      continuous_const.add (continuous_finsetSum _ fun b _ =>
        (continuous_activeW base baseW {root} seq b).smul continuous_const)
    have hcont_stp : Continuous (fun s : Fin seq.length → ℝ =>
        ham V t (stoppedW base baseW {root} seq s)) :=
      continuous_const.add (continuous_finsetSum _ fun b _ =>
        (continuous_stoppedW base baseW {root} seq b).smul continuous_const)
    have hstep_ftc : ∀ s : Fin seq.length → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
        ‖Matrix.trace (A * toAux β (ham V t (activeW base baseW {root} seq s)) 0 ins)‖ ≤
        ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖ +
          β * ∑ b ∈ bnd, activeW base baseW {root} seq s b *
            ∫ u in (0 : ℝ)..1,
              ‖Matrix.trace (A * duhamelAux β
                (ham V t (activeW base baseW {root} (seq ++ [b])
                  (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1)))))
                (bondOp t b) 0 ins)‖ := fun s hs_in => by
      let D : Matrix (Sector L N) (Sector L N) ℂ :=
        ∑ b ∈ bnd, activeW base baseW {root} seq s b • bondOp t b
      have hD_eq : D = ∑ b : Bond L, (if crosses X b then activeW base baseW {root} seq s b else 0) • bondOp t b := by
        simp only [D]; simp_rw [ite_smul, zero_smul]; rw [← Finset.sum_filter]
        refine Finset.sum_subset (fun b hb => by
          simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩) (fun b hb hnot => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have hnd : ¬ Disjoint (bondEndpoints b) base := fun hd => hnot ⟨hd, hb⟩
          have hcb : crosses base b := by
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨u, hu, huB⟩ := hnd
            obtain ⟨v, hv, _, _, hvX, _⟩ := hb
            exact ⟨u, hu, v, hv, huB, Finset.disjoint_left.mp hdisj hvX⟩
          simp [activeW_of_crosses_base hbw_cross {root} seq s hcb])
      have hH_eq : ham V t (activeW base baseW {root} seq s) =
          ham V t (stoppedW base baseW {root} seq s) + D := by
        simp only [ham, hD_eq, add_assoc]; congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← add_smul]; congr 1; unfold stoppedW; split_ifs <;> ring
      have hH_u : ∀ u : ℝ, ham V t (stoppedW base baseW {root} seq s) + u • D =
          ham V t (fun b => stoppedW base baseW {root} seq s b +
            u * (if crosses X b then activeW base baseW {root} seq s b else 0)) := fun u => by
        simp only [ham, hD_eq, add_assoc]; congr 1
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by rw [smul_smul, ← add_smul]
      have hftc := toAux_ftc β (ham V t (stoppedW base baseW {root} seq s)) D 0 ins
      rw [← hH_eq] at hftc
      have heq_sub : toAux β (ham V t (activeW base baseW {root} seq s)) 0 ins =
          toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins +
          (-β) • ∫ u in (0 : ℝ)..1,
            duhamelAux β (ham V t (stoppedW base baseW {root} seq s) + u • D) D 0 ins := by
        rw [← hftc]; abel
      rw [heq_sub, Matrix.mul_add, Matrix.trace_add]
      refine le_trans (norm_add_le _ _) (add_le_add_right ?_ _)
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, norm_mul,
        show ‖((-β : ℝ) : ℂ)‖ = β by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hβ]]
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      have hcont_D : Continuous (fun u : ℝ =>
          duhamelAux β (ham V t (stoppedW base baseW {root} seq s) + u • D) D 0 ins) :=
        continuous_duhamelAux β _ (continuous_const.add (continuous_id.smul continuous_const)) D 0 ins
      rw [trace_mul_integral A _ 0 1 (hcont_D.intervalIntegrable 0 1)]
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one) ?_
      have hrew_D : ∀ u : ℝ,
          duhamelAux β (ham V t (stoppedW base baseW {root} seq s) + u • D) D 0 ins =
          ∑ b ∈ bnd, activeW base baseW {root} seq s b •
            duhamelAux β (ham V t (activeW base baseW {root} (seq ++ [b])
              (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))))) (bondOp t b) 0 ins := fun u => by
        change duhamelAux β _ (∑ b ∈ bnd, activeW base baseW {root} seq s b • bondOp t b) 0 ins = _
        rw [duhamelAux_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [duhamelAux_smul, hH_u u]
        congr 2; congr 1; ext b'
        exact (activeW_append_snoc base baseW {root} seq b b' s u).symm
      have hcont_term : ∀ b ∈ bnd, Continuous (fun u : ℝ =>
          activeW base baseW {root} seq s b *
            ‖Matrix.trace (A * duhamelAux β (ham V t (activeW base baseW {root} (seq ++ [b])
              (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))))) (bondOp t b) 0 ins)‖) := fun b _ =>
        continuous_const.mul (Continuous.norm (continuous_trace_mul A
          (continuous_duhamelAux β _
            (continuous_const.add (continuous_finsetSum _ fun b' _ =>
              ((continuous_activeW base baseW {root} (seq ++ [b]) b').comp
                (continuous_pi fun j => (continuous_apply (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))).comp
                  ((continuous_snoc seq.length).comp (continuous_const.prodMk continuous_id)))).smul
                continuous_const))
            (bondOp t b) 0 ins)))
      calc (∫ u in (0 : ℝ)..1, ‖Matrix.trace (A *
              duhamelAux β (ham V t (stoppedW base baseW {root} seq s) + u • D) D 0 ins)‖)
          ≤ ∫ u in (0 : ℝ)..1, ∑ b ∈ bnd, activeW base baseW {root} seq s b *
              ‖Matrix.trace (A * duhamelAux β (ham V t (activeW base baseW {root} (seq ++ [b])
                (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))))) (bondOp t b) 0 ins)‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((Continuous.norm (continuous_trace_mul A hcont_D)).intervalIntegrable 0 1)
              ((continuous_finsetSum bnd hcont_term).intervalIntegrable 0 1) fun u _ => ?_
            rw [hrew_D u, Matrix.mul_sum, Matrix.trace_sum]
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
            rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul,
              Real.norm_of_nonneg (activeW_range hbw_range {root} seq hs_in b).1]
        _ = ∑ b ∈ bnd, activeW base baseW {root} seq s b *
              ∫ u in (0 : ℝ)..1, ‖Matrix.trace (A * duhamelAux β
                (ham V t (activeW base baseW {root} (seq ++ [b])
                  (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))))) (bondOp t b) 0 ins)‖ := by
            rw [intervalIntegral.integral_finsetSum (fun b hb => (hcont_term b hb).intervalIntegrable 0 1)]
            refine Finset.sum_congr rfl fun b _ => intervalIntegral.integral_const_mul _ _
    have hcont_b : ∀ b ∈ bnd, Continuous (fun s : Fin seq.length → ℝ =>
        seqMono {root} seq s * (activeW base baseW {root} seq s b *
          ∫ u in (0 : ℝ)..1, ‖Matrix.trace (A * duhamelAux β
            (ham V t (activeW base baseW {root} (seq ++ [b])
              (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))))) (bondOp t b) 0 ins)‖)) := fun b _ => by
      refine (continuous_seqMono _ _).mul ((continuous_activeW _ _ _ _ _).mul ?_)
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      refine Continuous.norm (continuous_trace_mul A (continuous_duhamelAux β _ ?_ (bondOp t b) 0 ins))
      refine continuous_const.add (continuous_finsetSum _ fun b' _ =>
        ((continuous_activeW base baseW {root} (seq ++ [b]) b').comp
          (continuous_pi fun j => (continuous_apply (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))).comp
            (continuous_snoc seq.length))).smul continuous_const)
    have hiter_le :
        iterInt seq.length (fun s => seqMono {root} seq s *
            ‖Matrix.trace (A * toAux β (ham V t (activeW base baseW {root} seq s)) 0 ins)‖) ≤
        iterInt seq.length (fun s => seqMono {root} seq s *
            ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖) +
          β * ∑ b ∈ bnd, iterInt (seq ++ [b]).length (fun s' => seqMono {root} (seq ++ [b]) s' *
            ‖Matrix.trace (A * duhamelAux β (ham V t (activeW base baseW {root} (seq ++ [b]) s'))
              (bondOp t b) 0 ins)‖) := by
      have hrhs_cont : Continuous (fun s : Fin seq.length → ℝ =>
          seqMono {root} seq s *
            ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖ +
          β * ∑ b ∈ bnd, seqMono {root} seq s * (activeW base baseW {root} seq s b *
            ∫ u in (0 : ℝ)..1, ‖Matrix.trace (A * duhamelAux β
              (ham V t (activeW base baseW {root} (seq ++ [b])
                (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))))) (bondOp t b) 0 ins)‖)) :=
        ((continuous_seqMono _ _).mul (Continuous.norm (continuous_trace_mul A
          (continuous_toAux β _ hcont_stp 0 ins)))).add
          (continuous_const.mul (continuous_finsetSum bnd hcont_b))
      have h1 := iterInt_mono seq.length
        ((continuous_seqMono _ _).mul (Continuous.norm (continuous_trace_mul A
          (continuous_toAux β _ hcont_act 0 ins))))
        hrhs_cont
        fun s hs_in => by
          have := mul_le_mul_of_nonneg_left (hstep_ftc s hs_in) (seqMono_nonneg {root} seq hs_in)
          rw [mul_add, ← mul_assoc, mul_comm (seqMono {root} seq s) β, mul_assoc,
            Finset.mul_sum] at this
          exact this
      rw [iterInt_add seq.length
        (f := fun s => seqMono {root} seq s * ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖)
        (g := fun s => β * ∑ b ∈ bnd, seqMono {root} seq s * (activeW base baseW {root} seq s b *
          ∫ u in (0 : ℝ)..1, ‖Matrix.trace (A * duhamelAux β
            (ham V t (activeW base baseW {root} (seq ++ [b])
              (fun j => Fin.snoc (α := fun _ => ℝ) s u (j.cast (by simp : (seq ++ [b]).length = seq.length + 1))))) (bondOp t b) 0 ins)‖))
        ((continuous_seqMono _ _).mul (Continuous.norm (continuous_trace_mul A
          (continuous_toAux β _ hcont_stp 0 ins))))
        (continuous_const.mul (continuous_finsetSum bnd hcont_b)),
        iterInt_const_mul, iterInt_sum bnd seq.length hcont_b] at h1
      refine le_trans h1 (add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq ?_) hβ.le) _)
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hlen : (seq ++ [b]).length = seq.length + 1 := by simp
      have hiter_eq : ∀ (n m : ℕ) (hnm : n = m) (f : (Fin n → ℝ) → ℝ),
          iterInt n f = iterInt m (fun s => f (fun j => s (j.cast hnm))) := by
        intro n m hnm f; subst hnm; rfl
      rw [hiter_eq (seq ++ [b]).length (seq.length + 1) hlen]
      change _ = iterInt seq.length (fun s => ∫ u in (0 : ℝ)..1, _)
      congr 1; ext s
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 1
      exact seqMono_append_mul hbw_out {root} seq b hb.1 s u
    have hstop_le : iterInt seq.length (fun s => seqMono {root} seq s *
          ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖) ≤
        insNormProd ins * (if stop X then seqWeight {root} seq * leafB seq else 0) := by
      by_cases hst : stop X
      · rw [if_pos hst]
        have h1 := iterInt_mono seq.length
          ((continuous_seqMono _ _).mul (Continuous.norm (continuous_trace_mul A
            (continuous_toAux β _ hcont_stp 0 ins))))
          ((continuous_seqMono _ _).mul continuous_const)
          fun s hs_in => mul_le_mul_of_nonneg_left
            (hleaf seq ins hvalid hdisj hst hs hn
              (fun p hp Y hY => hcomm p hp Y (Disjoint.mono_right Finset.subset_union_left hY)
                (Or.inr (Disjoint.mono_right Finset.subset_union_right hY))) s hs_in)
            (seqMono_nonneg {root} seq hs_in)
        calc iterInt seq.length (fun s => seqMono {root} seq s *
                ‖Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins)‖)
            ≤ iterInt seq.length (fun s => seqMono {root} seq s * (insNormProd ins * leafB seq)) := h1
          _ = iterInt seq.length (fun s => (insNormProd ins * leafB seq) * seqMono {root} seq s) := by
              congr 1; ext s; ring
          _ = insNormProd ins * (seqWeight {root} seq * leafB seq) := by
              rw [iterInt_const_mul, iterInt_seqMono]; ring
      · rw [if_neg hst, mul_zero]
        have hrootX : root ∈ X := verts_subset_verts {root} seq (Finset.mem_singleton_self root)
        have hzero : ∀ s : Fin seq.length → ℝ,
            Matrix.trace (A * toAux β (ham V t (stoppedW base baseW {root} seq s)) 0 ins) = 0 := fun s => by
          refine trace_eq_zero_of_charge_shift (Q := subsetCharge X)
            (q := ((∑ x ∈ X, q x : ℤ) : ℂ)) (by exact_mod_cast hstop_q X hdisj hrootX hst) (hqA X) ?_
          refine commute_toAux β ?_ 0 ins (fun p hp => hcomm p hp X hdisj (Or.inl (Finset.Subset.refl X)))
          refine (commute_subsetCharge_of_conserves hVc X).symm.add_right ?_
          refine Commute.sum_right _ _ _ fun b _ => ?_
          by_cases hcr : crosses X b
          · dsimp only [stoppedW]; rw [if_pos hcr]; simp
          · exact (bondOp_commute_subsetCharge_of_not_crosses t b X hcr).smul_right _
        simp_rw [hzero, norm_zero, mul_zero]; exact (iterInt_const seq.length 0).le
    have hbranch_le : ∀ b ∈ bnd,
        β * iterInt (seq ++ [b]).length (fun s' => seqMono {root} (seq ++ [b]) s' *
            ‖Matrix.trace (A * duhamelAux β (ham V t (activeW base baseW {root} (seq ++ [b]) s'))
              (bondOp t b) 0 ins)‖) ≤
        insNormProd ins * ((2 * β * |t|) * stopSum base root stop (2 * β * |t|) leafB (seq ++ [b])) := by
      intro b hb
      simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hvalid' : IsValidOrder {root} (seq ++ [b]).toFinset (seq ++ [b]) := by
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil]; simp [Finset.union_comm]
        simpa [Finset.union_comm] using hvalid.append_singleton hb.2
      have hdisj' : Disjoint (verts {root} (seq ++ [b])) base := by
        rw [verts_append_singleton]
        exact Finset.disjoint_union_left.mpr ⟨hdisj, hb.1⟩
      have hfuel' : (Finset.univ \ (base ∪ verts {root} (seq ++ [b]))).card ≤ fuel := by
        have hX'_card : (verts {root} (seq ++ [b])).card = X.card + 1 := by
          rw [verts_append_singleton]; exact crosses_card_union_eq_succ hL hb.2
        have hcard_u : (base ∪ verts {root} (seq ++ [b])).card = (base ∪ X).card + 1 := by
          rw [Finset.card_union_of_disjoint hdisj'.symm, Finset.card_union_of_disjoint hdisj.symm,
            hX'_card]; omega
        simp only [Finset.card_sdiff, Finset.inter_univ] at hfuel ⊢
        rw [hcard_u]; omega
      have hduh := iterInt_duhamel_pre_le
        (H := fun s' => ham V t (activeW base baseW {root} (seq ++ [b]) s'))
        (continuous_const.add (continuous_finsetSum _ fun b' _ =>
          (continuous_activeW base baseW {root} (seq ++ [b]) b').smul continuous_const))
        (opNormLe_bondOp hL t b)
        (continuous_seqMono {root} (seq ++ [b]))
        (fun s' hs' => seqMono_nonneg _ _ hs')
        (K := stopSum base root stop (2 * β * |t|) leafB (seq ++ [b]))
        (Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
          (seqWeight_nonneg _ _)) (hleafB_nn _))
        ins [] (by simp [InsSorted]) hs (fun _ h => by simp at h) hn
        (fun ins' hs' hn' hprod' hmem' => by
          simp only [insNormProd, List.map_nil, List.prod_nil, mul_one] at hprod' ⊢
          rw [← hprod']
          refine ih (seq ++ [b]) ins' hfuel' hvalid' hdisj' hs' hn' fun p hp Y hY hXY => ?_
          rcases hmem' p hp with hpb | h_nil | hpin
          · rw [hpb]
            have hnc : ¬ crosses Y b := by
              rcases hXY with hsub | hdisjY
              · rintro ⟨_, _, v, hv, _, hvY⟩
                exact hvY (hsub (by rw [verts_append_singleton]; exact Finset.mem_union_right _ hv))
              · rintro ⟨u, hu, _, _, huY, _⟩
                exact Finset.disjoint_left.mp hdisjY huY
                  (by rw [verts_append_singleton]; exact Finset.mem_union_right _ hu)
            exact bondOp_commute_subsetCharge_of_not_crosses t b Y hnc
          · cases h_nil
          · refine hcomm p hpin Y hY ?_
            rcases hXY with hsub | hdisjY
            · exact Or.inl (Finset.Subset.trans (by rw [verts_append_singleton]; exact Finset.subset_union_left) hsub)
            · exact Or.inr (Disjoint.mono_right (by rw [verts_append_singleton]; exact Finset.subset_union_left) hdisjY))
      simp only [lastTime, sub_zero, one_mul, toPre, Matrix.one_mul,
        show insNormProd ([] : List _) = 1 by rfl, mul_one] at hduh
      calc β * iterInt (seq ++ [b]).length (fun s' => seqMono {root} (seq ++ [b]) s' *
              ‖Matrix.trace (A * duhamelAux β (ham V t (activeW base baseW {root} (seq ++ [b]) s'))
                (bondOp t b) 0 ins)‖)
            ≤ β * (2 * |t| * insNormProd ins *
              stopSum base root stop (2 * β * |t|) leafB (seq ++ [b])) :=
            mul_le_mul_of_nonneg_left hduh hβ.le
        _ = insNormProd ins * ((2 * β * |t|) *
              stopSum base root stop (2 * β * |t|) leafB (seq ++ [b])) := by ring
    have hcombine :
        (if stop X then seqWeight {root} seq * leafB seq else 0) +
          ∑ b ∈ bnd, (2 * β * |t|) * stopSum base root stop (2 * β * |t|) leafB (seq ++ [b]) ≤
        stopSum base root stop (2 * β * |t|) leafB seq := by
      let S_all := (Finset.univ : Finset (AllSeqs L)).filter (IsStopExt base root stop seq)
      let f : AllSeqs L → ℝ := fun p =>
        (2 * β * |t|) ^ (p.1.val - seq.length) * seqWeight {root} p.2.toList * leafB p.2.toList
      have hf_nn : ∀ p, 0 ≤ f p := fun p =>
        mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (seqWeight_nonneg _ _)) (hleafB_nn _)
      let S_stop : Finset (AllSeqs L) := S_all.filter fun p => p.1.val = seq.length
      let S_br : Bond L → Finset (AllSeqs L) := fun b =>
        (Finset.univ : Finset (AllSeqs L)).filter (IsStopExt base root stop (seq ++ [b]))
      have hterm_stop : (if stop X then seqWeight {root} seq * leafB seq else 0) ≤
          ∑ p ∈ S_stop, f p := by
        split_ifs with hst
        · have hlen_lt : seq.length < Fintype.card (Site L) := by
            have hc := hvalid.verts_card hL
            have hlen := hvalid.length_eq_card
            have hle := Finset.card_le_univ (verts {root} seq)
            simp only [Finset.card_singleton] at hc; omega
          let p0 : AllSeqs L := ⟨⟨seq.length, hlen_lt⟩, ⟨seq, rfl⟩⟩
          have hp0 : p0 ∈ S_stop :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, List.prefix_refl seq, hvalid, hdisj, hst⟩, rfl⟩
          have h := Finset.single_le_sum (fun p _ => hf_nn p) hp0
          simpa [f, p0] using h
        · exact Finset.sum_nonneg fun p _ => hf_nn p
      have hterm_br : ∀ b ∈ bnd, (2 * β * |t|) * stopSum base root stop (2 * β * |t|) leafB (seq ++ [b]) =
          ∑ p ∈ S_br b, f p := fun b _ => by
        simp only [stopSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [S_br, Finset.mem_filter, Finset.mem_univ, true_and, IsStopExt] at hp
        have hlen_ge : (seq ++ [b]).length ≤ p.1.val := by
          have := hp.1.length_le; rw [p.2.toList_length] at this; exact this
        have hlen_eq : p.1.val - seq.length = (p.1.val - (seq ++ [b]).length) + 1 := by
          simp at hlen_ge ⊢; omega
        simp only [f, hlen_eq, pow_succ]; ring
      have hdisj_br : (bnd : Set (Bond L)).PairwiseDisjoint S_br := fun b₁ _ b₂ _ hne => by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
        simp only [S_br, Finset.mem_filter, Finset.mem_univ, true_and, IsStopExt] at hp1 hp2
        obtain ⟨r₁, hr₁⟩ := hp1.1
        obtain ⟨r₂, hr₂⟩ := hp2.1
        have heq := hr₁.trans hr₂.symm
        have := congrArg (fun l : List (Bond L) => l[seq.length]?) heq
        simpa [List.getElem?_append_right (le_refl seq.length)] using this
      have hdisj_sb : Disjoint S_stop (bnd.biUnion S_br) := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        simp only [S_stop, Finset.mem_filter] at hp1
        simp only [Finset.mem_biUnion, S_br, Finset.mem_filter, Finset.mem_univ, true_and, IsStopExt] at hp2
        obtain ⟨b, _, hpref, _⟩ := hp2
        have hle := hpref.length_le
        rw [p.2.toList_length] at hle
        simp at hle; omega
      have hsub_all : S_stop ∪ bnd.biUnion S_br ⊆ S_all := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact (Finset.mem_filter.mp hp).1
        · obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
          simp only [S_br, Finset.mem_filter, Finset.mem_univ, true_and, IsStopExt] at hpb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (List.prefix_append seq [b]).trans hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2⟩
      calc (if stop X then seqWeight {root} seq * leafB seq else 0) +
              ∑ b ∈ bnd, (2 * β * |t|) * stopSum base root stop (2 * β * |t|) leafB (seq ++ [b])
          ≤ ∑ p ∈ S_stop, f p + ∑ b ∈ bnd, ∑ p ∈ S_br b, f p :=
            add_le_add hterm_stop (le_of_eq (Finset.sum_congr rfl hterm_br))
        _ = ∑ p ∈ S_stop ∪ bnd.biUnion S_br, f p := by
            rw [Finset.sum_union hdisj_sb, Finset.sum_biUnion hdisj_br]
        _ ≤ ∑ p ∈ S_all, f p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun p _ _ => hf_nn p
    calc iterInt seq.length _
        ≤ iterInt seq.length _ + ∑ b ∈ bnd, β * iterInt (seq ++ [b]).length _ := by
          rw [← Finset.mul_sum]; exact hiter_le
      _ ≤ insNormProd ins * (if stop X then seqWeight {root} seq * leafB seq else 0) +
            ∑ b ∈ bnd, insNormProd ins * ((2 * β * |t|) * stopSum base root stop (2 * β * |t|) leafB (seq ++ [b])) :=
          add_le_add hstop_le (Finset.sum_le_sum hbranch_le)
      _ = insNormProd ins * ((if stop X then seqWeight {root} seq * leafB seq else 0) +
            ∑ b ∈ bnd, (2 * β * |t|) * stopSum base root stop (2 * β * |t|) leafB (seq ++ [b])) := by
          rw [← Finset.mul_sum, ← mul_add]
      _ ≤ insNormProd ins * stopSum base root stop (2 * β * |t|) leafB seq :=
          mul_le_mul_of_nonneg_left hcombine (insNormProd_nonneg hn)

def treeVerts (root : Site L) (T : Finset (Bond L)) : Finset (Site L) :=
  {root} ∪ T.biUnion bondEndpoints

lemma verts_eq_treeVerts {root : Site L} {T : Finset (Bond L)} {s : List (Bond L)}
    (hs : IsValidOrder {root} T s) : verts {root} s = treeVerts root T := by
  ext x; simp only [treeVerts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · intro hx
    have hrec : ∀ {R' : Finset (Site L)} {T' : Finset (Bond L)} {s' : List (Bond L)},
        IsValidOrder R' T' s' → x ∈ verts R' s' → x ∈ R' ∨ ∃ e ∈ T', x ∈ bondEndpoints e := by
      intro R' T' s' hs'
      induction s' generalizing R' T' with
      | nil => intro hx'; exact Or.inl hx'
      | cons b rest ih =>
        intro hx'; rw [verts_cons] at hx'
        rcases ih hs'.2.2 hx' with hxR | ⟨e, he, hxe⟩
        · rcases Finset.mem_union.mp hxR with h | h
          · exact Or.inl h
          · exact Or.inr ⟨b, hs'.1, h⟩
        · exact Or.inr ⟨e, Finset.mem_of_mem_erase he, hxe⟩
    simpa using hrec hs hx
  · rintro (rfl | ⟨e, heT, hxe⟩)
    · exact verts_subset_verts {x} s (Finset.mem_singleton_self x)
    · exact bondEndpoints_subset_verts {root} s (by rw [← List.mem_toFinset, hs.toFinset_eq]; exact heT) hxe

lemma treeVerts_card_le (hL : 3 ≤ L) {root : Site L} {T : Finset (Bond L)}
    (hT : IsTreeExt {root} T) : (treeVerts root T).card = T.card + 1 := by
  obtain ⟨s, hs⟩ := hT
  rw [← verts_eq_treeVerts hs, hs.verts_card hL, Finset.card_singleton, add_comm]

lemma stopSum_nil_le_treeSum (hL : 3 ≤ L)
    (base : Finset (Site L)) (root : Site L) (stop : Finset (Site L) → Prop)
    {α : ℝ} (hα : 0 ≤ α)
    (g : Finset (Site L) → ℝ) (hg_nn : ∀ X, 0 ≤ g X)
    (f : Finset (Bond L) → ℝ)
    (hf_eq : ∀ T : Finset (Bond L), IsTreeExt {root} T → g (treeVerts root T) = f T) :
    letI := Classical.decPred fun T : Finset (Bond L) => IsTreeExt {root} T ∧ stop (treeVerts root T)
    stopSum base root stop α (fun seq => g (verts {root} seq)) [] ≤
      ∑ T ∈ (Finset.univ : Finset (Finset (Bond L))).filter
        (fun T => IsTreeExt {root} T ∧ stop (treeVerts root T)),
        α ^ T.card * f T := by
  classical
  let validTrees : Finset (Finset (Bond L)) :=
    Finset.univ.filter fun T => IsTreeExt {root} T ∧ stop (treeVerts root T)
  let P_all : Finset (AllSeqs L) :=
    Finset.univ.filter (IsStopExt base root stop [])
  calc stopSum base root stop α (fun seq => g (verts {root} seq)) []
      = ∑ p ∈ P_all, α ^ p.1.val * seqWeight {root} p.2.toList * f p.2.toList.toFinset := by
        unfold stopSum
        have hP : (Finset.univ : Finset (AllSeqs L)).filter (IsStopExt base root stop []) = P_all := by
          ext p; simp [P_all]
        refine Finset.sum_congr hP fun p hp => ?_
        simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and, IsStopExt] at hp
        simp only [List.length_nil, Nat.sub_zero, verts_eq_treeVerts hp.2.1,
          hf_eq _ ⟨p.2.toList, hp.2.1⟩]
    _ = ∑ T ∈ validTrees,
          ∑ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T),
            α ^ p.1.val * seqWeight {root} p.2.toList * f T := by
        have hrew : ∑ T ∈ validTrees, ∑ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T),
              α ^ p.1.val * seqWeight {root} p.2.toList * f T =
            ∑ T ∈ validTrees, ∑ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T),
              α ^ p.1.val * seqWeight {root} p.2.toList * f p.2.toList.toFinset :=
          Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p hp => by
            rw [(Finset.mem_filter.mp hp).2]
        rw [hrew, ← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, P_all, validTrees,
            Finset.mem_univ, true_and, IsStopExt]
          constructor
          · intro hp
            refine ⟨p.2.toList.toFinset, ⟨⟨p.2.toList, hp.2.1⟩, ?_⟩, hp, rfl⟩
            rw [← verts_eq_treeVerts hp.2.1]; exact hp.2.2.2
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro T₁ _ T₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
          rw [← (Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
    _ ≤ ∑ T ∈ validTrees, α ^ T.card * f T := by
        refine Finset.sum_le_sum fun T hT => ?_
        simp only [validTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hsum_le : ∑ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T),
            seqWeight {root} p.2.toList ≤
            ∑ v ∈ (Finset.univ : Finset (List.Vector (Bond L) T.card)).filter
              (fun v => IsValidOrder {root} T v.toList),
            seqWeight {root} v.toList := by
          let f_inj : AllSeqs L → List.Vector (Bond L) T.card := fun p =>
            if h : p.1.val = T.card then ⟨p.2.toList, by rw [List.Vector.toList_length, h]⟩
            else List.Vector.replicate T.card ((0 : Site L), (0 : Fin 3))
          have hmap : ∀ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T),
              p.1.val = T.card ∧ IsValidOrder {root} T p.2.toList := fun p hp => by
            simp only [Finset.mem_filter, P_all, Finset.mem_univ, true_and, IsStopExt] at hp
            have hv : IsValidOrder {root} T p.2.toList := hp.2 ▸ hp.1.2.1
            have hlen := hv.length_eq_card; rw [List.Vector.toList_length] at hlen
            exact ⟨hlen, hv⟩
          calc ∑ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T), seqWeight {root} p.2.toList
              = ∑ v ∈ (P_all.filter (fun p => p.2.toList.toFinset = T)).image f_inj,
                  seqWeight {root} v.toList := by
                rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => by
                  have h1 := (hmap p₁ hp₁).1; have h2 := (hmap p₂ hp₂).1
                  simp only [f_inj, h1, h2, ↓reduceDIte] at heq
                  have hlen_eq : p₁.1 = p₂.1 := Fin.ext (h1.trans h2.symm)
                  rcases p₁ with ⟨k₁, v₁⟩; rcases p₂ with ⟨k₂, v₂⟩
                  cases hlen_eq; congr 1
                  exact Subtype.ext (congrArg (fun x : List.Vector (Bond L) T.card => x.toList) heq))]
                refine Finset.sum_congr rfl fun p hp => by simp [f_inj, (hmap p hp).1]
            _ ≤ ∑ v ∈ (Finset.univ : Finset (List.Vector (Bond L) T.card)).filter
                  (fun v => IsValidOrder {root} T v.toList),
                  seqWeight {root} v.toList := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_)
                  (fun _ _ _ => seqWeight_nonneg _ _)
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                simp only [f_inj, (hmap p hp).1, ↓reduceDIte]
                exact (hmap p hp).2
        have h1_eq := sum_seqWeight_eq_one hL T.card {root} T rfl hT.1
        have hf_nn : 0 ≤ f T := by rw [← hf_eq T hT.1]; exact hg_nn _
        calc ∑ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T),
                α ^ p.1.val * seqWeight {root} p.2.toList * f T
            = α ^ T.card * f T * ∑ p ∈ P_all.filter (fun p => p.2.toList.toFinset = T),
                seqWeight {root} p.2.toList := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_
              simp only [Finset.mem_filter, P_all, Finset.mem_univ, true_and, IsStopExt] at hp
              have hlen : p.1.val = T.card := by
                have hv : IsValidOrder {root} T p.2.toList := hp.2 ▸ hp.1.2.1
                have := hv.length_eq_card; rwa [List.Vector.toList_length] at this
              simp only [hlen]; ring
          _ ≤ α ^ T.card * f T * 1 :=
              mul_le_mul_of_nonneg_left (hsum_le.trans_eq h1_eq) (mul_nonneg (pow_nonneg hα _) hf_nn)
          _ = α ^ T.card * f T := mul_one _
    _ = _ := Finset.sum_congr (by ext T; simp [validTrees]) (fun _ _ => rfl)

end StoppingTree


/-! ## Section 6: Universal Cover Tree Counting and Numerical Margins -/

section TreeCount

variable {L : ℕ} [NeZero L]

abbrev Dir := Fin 3 × Bool

def Dir.opp (d : Dir) : Dir := (d.1, !d.2)

@[simp] lemma Dir.opp_opp (d : Dir) : d.opp.opp = d := by
  cases d with | mk a f => cases f <;> rfl

def dirNeighbor (x : Site L) (d : Dir) : Site L :=
  if d.2 then forwardNeighbor x d.1 else backwardNeighbor x d.1

def dirBond (x : Site L) (d : Dir) : Bond L :=
  if d.2 then (x, d.1) else (backwardNeighbor x d.1, d.1)

lemma forward_backward_cancel (x : Site L) (a : Fin 3) :
    forwardNeighbor (backwardNeighbor x a) a = x := by
  ext j; simp only [forwardNeighbor, backwardNeighbor]; split_ifs <;> ring

lemma backward_forward_cancel (x : Site L) (a : Fin 3) :
    backwardNeighbor (forwardNeighbor x a) a = x := by
  ext j; simp only [forwardNeighbor, backwardNeighbor]; split_ifs <;> ring

@[simp] lemma dirNeighbor_opp (x : Site L) (d : Dir) :
    dirNeighbor (dirNeighbor x d) d.opp = x := by
  cases d with
  | mk a f =>
    cases f <;> simp [Dir.opp, dirNeighbor, forward_backward_cancel, backward_forward_cancel]

@[simp] lemma dirBond_opp (x : Site L) (d : Dir) :
    dirBond (dirNeighbor x d) d.opp = dirBond x d := by
  cases d with
  | mk a f =>
    cases f <;> simp [Dir.opp, dirNeighbor, dirBond, forward_backward_cancel, backward_forward_cancel]

lemma dirBond_endpoints (x : Site L) (d : Dir) :
    bondEndpoints (dirBond x d) = {x, dirNeighbor x d} := by
  cases d with
  | mk a f =>
    cases f
    · simp only [dirBond, dirNeighbor, Bool.false_eq_true, ↓reduceIte, bondEndpoints,
        forward_backward_cancel]
      ext y; simp [or_comm]
    · simp [dirBond, dirNeighbor, bondEndpoints]

lemma dirNeighbor_ne (hL : 3 ≤ L) (x : Site L) (d : Dir) :
    dirNeighbor x d ≠ x := by
  cases d with
  | mk a f =>
    cases f
    · exact backwardNeighbor_ne hL x a
    · exact forwardNeighbor_ne hL x a

lemma dirNeighbor_injective (hL : 3 ≤ L) (x : Site L) :
    Function.Injective (dirNeighbor x) := by
  intro ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ h
  by_cases ha : a₁ = a₂
  · subst ha
    cases f₁ <;> cases f₂
    · rfl
    · exact absurd h.symm (forward_backward_ne hL x a₁)
    · exact absurd h (forward_backward_ne hL x a₁)
    · rfl
  · exfalso
    have h1 := congrFun h a₁
    have h0 : ∀ s : ZMod L, s - 1 = s → False := fun s hs => by
      have : (1 : ZMod L) = 0 := by linear_combination -hs
      have hv := congrArg ZMod.val this
      rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have h0' : ∀ s : ZMod L, s + 1 = s → False := fun s hs => by
      have : (1 : ZMod L) = 0 := by linear_combination hs
      have hv := congrArg ZMod.val this
      rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have h10 : (1 : ZMod L) ≠ 0 := by
      intro h; have hv := congrArg ZMod.val h
      rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
    cases f₁ <;> cases f₂ <;> simp [dirNeighbor, forwardNeighbor, backwardNeighbor, ha] at h1
    · exact h10 h1
    · exact h10 h1
    · exact h10 h1
    · exact h10 h1

lemma dirBond_injective (hL : 3 ≤ L) (x : Site L) :
    Function.Injective (dirBond x) := by
  intro d₁ d₂ h
  have hend : bondEndpoints (dirBond x d₁) = bondEndpoints (dirBond x d₂) := by rw [h]
  rw [dirBond_endpoints, dirBond_endpoints] at hend
  have hmem : dirNeighbor x d₁ ∈ ({x, dirNeighbor x d₂} : Finset (Site L)) := by
    rw [← hend]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact dirNeighbor_injective hL x (hmem.resolve_left (dirNeighbor_ne hL x d₁))

lemma exists_dirBond_of_mem_endpoints {u : Site L} {b : Bond L}
    (hu : u ∈ bondEndpoints b) : ∃ d : Dir, dirBond u d = b := by
  rcases b with ⟨x, a⟩
  simp only [bondEndpoints, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨(a, true), rfl⟩
  · exact ⟨(a, false), by simp [dirBond, backward_forward_cancel]⟩

noncomputable def dir_equiv_fin6 : Dir ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by decide)

noncomputable def otherDir_equiv_fin5 (d_in : Dir) : {d : Dir // d ≠ d_in} ≃ Fin 5 :=
  Fintype.equivFinOfCardEq (by revert d_in; decide)

noncomputable def dirOfFin6 (i : Fin 6) : Dir := dir_equiv_fin6.symm i
noncomputable def otherDirOfFin5 (d_in : Dir) (i : Fin 5) : Dir := ((otherDir_equiv_fin5 d_in).symm i).val

lemma otherDirOfFin5_ne (d_in : Dir) (i : Fin 5) : otherDirOfFin5 d_in i ≠ d_in :=
  ((otherDir_equiv_fin5 d_in).symm i).property

lemma mem_range_otherDirOfFin5 {d_in d : Dir} (hd : d ≠ d_in) :
    ∃ i : Fin 5, otherDirOfFin5 d_in i = d :=
  ⟨otherDir_equiv_fin5 d_in ⟨d, hd⟩, by simp [otherDirOfFin5]⟩

def BTree : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 5 → Option (BTree n)

def BTree.edges : ∀ {n : ℕ}, BTree n → ℕ
  | 0, _ => 0
  | _ + 1, ch => ∑ i : Fin 5, match ch i with | none => 0 | some t => 1 + t.edges

noncomputable instance BTree.instFintype : ∀ n : ℕ, Fintype (BTree n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
      haveI : Fintype (BTree n) := BTree.instFintype n
      inferInstanceAs (Fintype (Fin 5 → Option (BTree n)))

def RTree (n : ℕ) := Fin 6 → Option (BTree n)

noncomputable instance RTree.instFintype (n : ℕ) : Fintype (RTree n) := by
  unfold RTree; infer_instance

def RTree.edges {n : ℕ} (t : RTree n) : ℕ :=
  ∑ i : Fin 6, match t i with | none => 0 | some b => 1 + b.edges

lemma sum_BTree_edges_succ (n : ℕ) (x : ℝ) :
    ∑ t : BTree (n + 1), x ^ t.edges = (1 + x * ∑ b : BTree n, x ^ b.edges) ^ 5 := by
  change ∑ ch : Fin 5 → Option (BTree n), x ^ BTree.edges (n := n + 1) ch = _
  have hterm : ∀ ch : Fin 5 → Option (BTree n),
      x ^ BTree.edges (n := n + 1) ch = ∏ i : Fin 5, match ch i with | none => (1 : ℝ) | some b => x ^ (1 + b.edges) := by
    intro ch
    have hsum_eq : BTree.edges (n := n + 1) ch = ∑ i : Fin 5, match ch i with | none => 0 | some b => 1 + b.edges := rfl
    rw [hsum_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => by cases ch i <;> simp
  simp_rw [hterm]
  let g : Option (BTree n) → ℝ := fun o => match o with | none => 1 | some b => x ^ (1 + b.edges)
  change ∑ t : Fin 5 → Option (BTree n), ∏ i : Fin 5, g (t i) = _
  exact (Fintype.prod_sum (fun (_ : Fin 5) => g)).symm.trans (by
    have hopt : ∑ o : Option (BTree n), g o = 1 + x * ∑ b : BTree n, x ^ b.edges := by
      rw [Fintype.sum_option]; simp only [g, pow_add, pow_one, ← Finset.mul_sum]
    simp [hopt])

lemma sum_BTree_edges_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 256 / 3125) (n : ℕ) :
    ∑ t : BTree n, x ^ t.edges ≤ 3125 / 1024 := by
  induction n with
  | zero =>
    have h : ∑ t : BTree 0, x ^ t.edges = 1 := by
      change ∑ _t : Unit, x ^ (0 : ℕ) = 1; simp
    rw [h]; norm_num
  | succ n ih =>
    rw [sum_BTree_edges_succ]
    have hnn : 0 ≤ ∑ b : BTree n, x ^ b.edges := Finset.sum_nonneg fun _ _ => pow_nonneg hx0 _
    calc (1 + x * ∑ b : BTree n, x ^ b.edges) ^ 5
        ≤ (5 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) 5
      _ = 3125 / 1024 := by norm_num

lemma sum_RTree_edges_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 256 / 3125) (n : ℕ) :
    ∑ t : RTree n, x ^ t.edges ≤ 15625 / 4096 := by
  have hterm : ∀ t : RTree n,
      x ^ t.edges = ∏ i : Fin 6, match t i with | none => (1 : ℝ) | some b => x ^ (1 + b.edges) := by
    intro t; simp only [RTree.edges]; rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => by cases t i <;> simp
  simp_rw [hterm]
  have hsum : ∑ t : RTree n, ∏ i : Fin 6,
      (match t i with | none => (1 : ℝ) | some b => x ^ (1 + b.edges)) =
      (1 + x * ∑ b : BTree n, x ^ b.edges) ^ 6 := by
    let g : Option (BTree n) → ℝ := fun o => match o with | none => 1 | some b => x ^ (1 + b.edges)
    change ∑ t : Fin 6 → Option (BTree n), ∏ i : Fin 6, g (t i) = _
    exact (Fintype.prod_sum (fun (_ : Fin 6) => g)).symm.trans (by
      have hopt : ∑ o : Option (BTree n), g o = 1 + x * ∑ b : BTree n, x ^ b.edges := by
        rw [Fintype.sum_option]; simp only [g, pow_add, pow_one, ← Finset.mul_sum]
      simp [hopt])

  rw [hsum]
  have hnn : 0 ≤ ∑ b : BTree n, x ^ b.edges := Finset.sum_nonneg fun _ _ => pow_nonneg hx0 _
  have hb := sum_BTree_edges_le hx0 hx1 n
  calc (1 + x * ∑ b : BTree n, x ^ b.edges) ^ 6
      ≤ (5 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) 6
    _ = 15625 / 4096 := by norm_num

def Reach (E : Finset (Bond L)) (a b : Site L) : Prop :=
  Relation.ReflTransGen (fun x y => ∃ e ∈ E, bondEndpoints e = {x, y}) a b

lemma Reach.symm {E : Finset (Bond L)} {a b : Site L} (h : Reach E a b) : Reach E b a := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih =>
    obtain ⟨e, he, hend⟩ := hxy
    refine .head ⟨e, he, ?_⟩ ih
    rw [hend]; ext z; simp [or_comm]

lemma Reach.trans {E : Finset (Bond L)} {a b c : Site L}
    (h1 : Reach E a b) (h2 : Reach E b c) : Reach E a c :=
  Relation.ReflTransGen.trans h1 h2

lemma Reach.mono {E₁ E₂ : Finset (Bond L)} (hsub : E₁ ⊆ E₂) {a b : Site L}
    (h : Reach E₁ a b) : Reach E₂ a b :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, hend⟩ => ⟨e, hsub he, hend⟩) _ _ h

lemma comp_eq_of_reach {α : Type*} {E : Finset (Bond L)} {comp : Site L → α}
    (hc : ∀ e ∈ E, ∀ x ∈ bondEndpoints e, ∀ y ∈ bondEndpoints e, comp x = comp y)
    {a b : Site L} (hr : Reach E a b) : comp a = comp b := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨e, he, hend⟩ := hstep
    exact ih.trans (hc e he _ (by rw [hend]; simp) _ (by rw [hend]; simp))

lemma exists_comp_coloring (hL : 3 ≤ L) {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq) :
    ∃ comp : Site L → Site L,
      (∀ r ∈ R, comp r = r) ∧
      (∀ e ∈ T, ∀ x ∈ bondEndpoints e, ∀ y ∈ bondEndpoints e, comp x = comp y) := by
  induction seq generalizing R T with
  | nil => rw [h]; exact ⟨id, fun _ _ => rfl, fun _ he => by simp at he⟩
  | cons b rest ih =>
    rcases h with ⟨hbT, hcr, hrest⟩
    obtain ⟨p, hp, q, hq, hpR, hqR⟩ := hcr
    have hne : p ≠ q := fun he => hqR (he ▸ hpR)
    have hpair : bondEndpoints b = {p, q} := by
      have hs : {p, q} ⊆ bondEndpoints b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hs
        (by rw [bondEndpoints_card hL b, Finset.card_pair hne])).symm
    have hR_eq : R ∪ bondEndpoints b = insert q R := by
      rw [hpair]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz => hz.elim Or.inr (fun hy => hy.elim (fun he => Or.inr (he ▸ hpR)) Or.inl),
        fun hz => hz.elim (fun he => Or.inr (Or.inr he)) Or.inl⟩
    rw [hR_eq] at hrest
    obtain ⟨comp', hfix', hconst'⟩ := ih hrest
    refine ⟨fun x => if comp' x = q then p else comp' x, ?_, ?_⟩
    · intro r hr; dsimp only
      rw [hfix' r (Finset.mem_insert_of_mem hr)]
      simp [show r ≠ q from fun he => hqR (he ▸ hr)]
    · intro e he x hx y hy
      by_cases heb : e = b
      · subst heb; rw [hpair] at hx hy
        have hcp := hfix' p (Finset.mem_insert_of_mem hpR)
        have hcq := hfix' q (Finset.mem_insert_self q R)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hcp, hcq, hne]
      · simp [hconst' e (Finset.mem_erase.mpr ⟨heb, he⟩) x hx y hy]

lemma exists_cut_coloring (hL : 3 ≤ L) {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq)
    {e : Bond L} {a b : Site L} (he : e ∈ T) (hend : bondEndpoints e = {a, b}) :
    ∃ col : Site L → Bool,
      col a = true ∧ col b = false ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, col r₁ = col r₂) ∧
      (∀ e' ∈ T.erase e, ∀ x ∈ bondEndpoints e', ∀ y ∈ bondEndpoints e', col x = col y) := by
  induction seq generalizing R T with
  | nil => simp [IsValidOrder] at h; subst h; simp at he
  | cons c rest ih =>
    rcases h with ⟨hcT, hcr, hrest⟩
    obtain ⟨p, hp, q, hq, hpR, hqR⟩ := hcr
    have hne : p ≠ q := fun h => hqR (h ▸ hpR)
    have hpair : bondEndpoints c = {p, q} := by
      have hs : {p, q} ⊆ bondEndpoints c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hs
        (by rw [bondEndpoints_card hL c, Finset.card_pair hne])).symm
    have hR_eq : R ∪ bondEndpoints c = insert q R := by
      rw [hpair]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz => hz.elim Or.inr (fun hy => hy.elim (fun h => Or.inr (h ▸ hpR)) Or.inl),
        fun hz => hz.elim (fun h => Or.inr (Or.inr h)) Or.inl⟩
    rw [hR_eq] at hrest
    by_cases hec : e = c
    · subst hec
      obtain ⟨comp, hfix, hconst⟩ := exists_comp_coloring hL hrest
      have hcp := hfix p (Finset.mem_insert_of_mem hpR)
      have hcq := hfix q (Finset.mem_insert_self q R)
      have hne_ab : a ≠ b := by
        intro hab; rw [hab, Finset.pair_eq_singleton] at hend
        have := bondEndpoints_card hL e; rw [hend, Finset.card_singleton] at this; omega
      have ha : a ∈ ({p, q} : Finset (Site L)) := by rw [← hpair, hend]; simp
      have hb : b ∈ ({p, q} : Finset (Site L)) := by rw [← hpair, hend]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hne_ab
      · refine ⟨fun x => decide (comp x ≠ q), by rw [ha]; simp [hcp, hne], by rw [hb]; simp [hcq], ?_,
          fun e' he' x hx y hy => by simp [hconst e' he' x hx y hy]⟩
        intro r₁ hr₁ r₂ hr₂
        have h1 := hfix r₁ (Finset.mem_insert_of_mem hr₁)
        have h2 := hfix r₂ (Finset.mem_insert_of_mem hr₂)
        simp [h1, h2, show r₁ ≠ q from fun h => hqR (h ▸ hr₁),
          show r₂ ≠ q from fun h => hqR (h ▸ hr₂)]
      · refine ⟨fun x => decide (comp x = q), by rw [ha]; simp [hcq], by rw [hb]; simp [hcp, hne], ?_,
          fun e' he' x hx y hy => by simp [hconst e' he' x hx y hy]⟩
        intro r₁ hr₁ r₂ hr₂
        have h1 := hfix r₁ (Finset.mem_insert_of_mem hr₁)
        have h2 := hfix r₂ (Finset.mem_insert_of_mem hr₂)
        simp [h1, h2, show r₁ ≠ q from fun h => hqR (h ▸ hr₁),
          show r₂ ≠ q from fun h => hqR (h ▸ hr₂)]
      · exact absurd (ha.trans hb.symm) hne_ab
    · obtain ⟨col, ha, hb, hRcol, hconst⟩ := ih hrest (Finset.mem_erase.mpr ⟨hec, he⟩)
      refine ⟨col, ha, hb,
        fun r₁ hr₁ r₂ hr₂ => hRcol r₁ (Finset.mem_insert_of_mem hr₁) r₂ (Finset.mem_insert_of_mem hr₂),
        fun e' he' x hx y hy => ?_⟩
      by_cases he'c : e' = c
      · subst he'c; rw [hpair] at hx hy
        have hpq := hRcol p (Finset.mem_insert_of_mem hpR) q (Finset.mem_insert_self q R)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hpq]
      · exact hconst e' (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1, Finset.mem_erase.mpr
          ⟨he'c, (Finset.mem_erase.mp he').2⟩⟩) x hx y hy

lemma filter_isValidOrder_of_comp (hL : 3 ≤ L) {R : Finset (Site L)} {T : Finset (Bond L)}
    {seq : List (Bond L)} (h : IsValidOrder R T seq)
    {S : Finset (Site L)} {T' : Finset (Bond L)}
    (hT'_sub : T' ⊆ T)
    (hsub_S : ∀ e ∈ T', bondEndpoints e ⊆ S)
    (hcomp : ∀ e ∈ T, ∀ x ∈ bondEndpoints e, x ∈ S → e ∈ T') :
    IsTreeExt (R ∩ S) T' := by
  induction seq generalizing R T T' with
  | nil =>
    rw [h] at hT'_sub
    exact ⟨[], by simp [IsValidOrder, Finset.subset_empty.mp hT'_sub]⟩
  | cons b rest ih =>
    rcases h with ⟨hbT, hcr, hrest⟩
    by_cases hbS : b ∈ T'
    · obtain ⟨p, hp, q, hq, hpR, hqR⟩ := hcr
      have hb_sub : bondEndpoints b ⊆ S := hsub_S b hbS
      have hcr' : crosses (R ∩ S) b :=
        ⟨p, hp, q, hq, Finset.mem_inter.mpr ⟨hpR, hb_sub hp⟩,
          fun hm => hqR (Finset.mem_inter.mp hm).1⟩
      have hunion : (R ∪ bondEndpoints b) ∩ S = (R ∩ S) ∪ bondEndpoints b := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hr => Or.inl ⟨hr, h2⟩) Or.inr,
          fun h => h.elim (fun ⟨hr, hs⟩ => ⟨Or.inl hr, hs⟩) (fun hb => ⟨Or.inr hb, hb_sub hb⟩)⟩
      obtain ⟨seq', hseq'⟩ := ih hrest (Finset.erase_subset_erase b hT'_sub)
        (fun e he => hsub_S e (Finset.mem_of_mem_erase he))
        (fun e he x hx hxS => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp he).1, hcomp e (Finset.mem_of_mem_erase he) x hx hxS⟩)
      rw [hunion] at hseq'
      exact ⟨b :: seq', hbS, hcr', hseq'⟩
    · have hdisj : Disjoint (bondEndpoints b) S :=
        Finset.disjoint_left.mpr fun x hx hxS => hbS (hcomp b hbT x hx hxS)
      have hunion : (R ∪ bondEndpoints b) ∩ S = R ∩ S := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_right (Finset.disjoint_right.mp hdisj h2), h2⟩,
          fun ⟨hr, hs⟩ => ⟨Or.inl hr, hs⟩⟩
      obtain ⟨seq', hseq'⟩ := ih hrest
        (fun e he => Finset.mem_erase.mpr ⟨fun h => hbS (h ▸ he), hT'_sub he⟩)
        hsub_S (fun e he x hx hxS => hcomp e (Finset.mem_of_mem_erase he) x hx hxS)
      rw [hunion] at hseq'
      exact ⟨seq', hseq'⟩

lemma reach_cut_disjoint (hL : 3 ≤ L) {T_amb : Finset (Bond L)} {x₀ : Site L}
    (hT_amb : IsTreeExt {x₀} T_amb) {b : Bond L} {u p : Site L}
    (hb : b ∈ T_amb) (hend : bondEndpoints b = {u, p}) :
    letI := Classical.decPred (Reach (T_amb.erase b) u)
    p ∉ Finset.univ.filter fun w : Site L => Reach (T_amb.erase b) u w := by
  obtain ⟨col, hcu, hcp, _, hconst⟩ := exists_cut_coloring hL hT_amb.choose_spec hb hend
  intro hpS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpS
  have := comp_eq_of_reach hconst hpS
  rw [hcu, hcp] at this; exact absurd this (by decide)

lemma reach_closed_edge (hL : 3 ≤ L) {T_amb : Finset (Bond L)} {b : Bond L} {u : Site L}
    {e : Bond L} (he : e ∈ T_amb) (hne : e ≠ b) {w : Site L}
    (hw : w ∈ bondEndpoints e) (hr : Reach (T_amb.erase b) u w) :
    letI := Classical.decPred (Reach (T_amb.erase b) u)
    bondEndpoints e ⊆ Finset.univ.filter fun z : Site L => Reach (T_amb.erase b) u z := by
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases eq_or_ne z w with rfl | hzw
  · exact hr
  · have hp : bondEndpoints e = {w, z} := by
      have hs : {w, z} ⊆ bondEndpoints e := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hs
        (by rw [bondEndpoints_card hL e, Finset.card_pair hzw.symm])).symm
    exact hr.trans (.single ⟨e, Finset.mem_erase.mpr ⟨hne, he⟩, hp⟩)

noncomputable def encodeB (T : Finset (Bond L)) (u : Site L) (d_in : Dir) : ∀ n : ℕ, BTree n
  | 0 => ()
  | n + 1 => fun i =>
      let d := otherDirOfFin5 d_in i
      if dirBond u d ∈ T then some (encodeB T (dirNeighbor u d) d.opp n) else none

noncomputable def decodeB (u : Site L) (d_in : Dir) : ∀ {n : ℕ}, BTree n → Finset (Bond L)
  | 0, _ => ∅
  | _ + 1, ch =>
      Finset.univ.biUnion fun i : Fin 5 =>
        let d := otherDirOfFin5 d_in i
        match ch i with
        | none => ∅
        | some b => insert (dirBond u d) (decodeB (dirNeighbor u d) d.opp b)

noncomputable def encodeR (T : Finset (Bond L)) (x₀ : Site L) (n : ℕ) : RTree n :=
  fun i =>
    let d := dirOfFin6 i
    if dirBond x₀ d ∈ T then some (encodeB T (dirNeighbor x₀ d) d.opp n) else none

noncomputable def decodeR (x₀ : Site L) {n : ℕ} (t : RTree n) : Finset (Bond L) :=
  Finset.univ.biUnion fun i : Fin 6 =>
    let d := dirOfFin6 i
    match t i with
    | none => ∅
    | some b => insert (dirBond x₀ d) (decodeB (n := n) (dirNeighbor x₀ d) d.opp b)

lemma reach_avoid_parent_edge (hL : 3 ≤ L) {E : Finset (Bond L)} {b b' : Bond L} {u v w : Site L}
    (hu_in : u ∈ bondEndpoints b)
    (hu_not : ¬ Reach (E.erase b') v u)
    (hr : Reach (E.erase b') v w) :
    Reach ((E.erase b).erase b') v w := by
  induction hr with
  | refl => exact .refl
  | @tail y z hvy hstep ih =>
    obtain ⟨e, he, hend⟩ := hstep
    by_cases heb : e = b
    · subst heb
      have hu_yz : u = y ∨ u = z := by
        rw [hend] at hu_in; simpa using hu_in
      exfalso; apply hu_not
      rcases hu_yz with rfl | rfl
      · exact hvy
      · exact hvy.tail ⟨e, he, hend⟩
    · exact ih.tail ⟨e, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1,
        Finset.mem_erase.mpr ⟨heb, (Finset.mem_erase.mp he).2⟩⟩, hend⟩


lemma reach_step_first (hL : 3 ≤ L) {E : Finset (Bond L)} {u w : Site L}
    (hr : Reach E u w) (hne : u ≠ w) :
    ∃ (d : Dir), dirBond u d ∈ E ∧ Reach (E.erase (dirBond u d)) (dirNeighbor u d) w := by
  induction hr with
  | refl => exact absurd rfl hne
  | @tail x y hux hxy ih =>
    obtain ⟨e, he, hend⟩ := hxy
    by_cases hux_eq : u = x
    · subst hux_eq
      obtain ⟨d, hd⟩ := exists_dirBond_of_mem_endpoints (u := u) (b := e) (by rw [hend]; simp)
      have hy_eq : y = dirNeighbor u d := by
        have hp := dirBond_endpoints u d; rw [hd, hend] at hp
        have : y ∈ ({u, dirNeighbor u d} : Finset (Site L)) := by rw [← hp]; simp
        exact (Finset.mem_insert.mp this).resolve_left hne.symm |> Finset.mem_singleton.mp
      exact ⟨d, hd ▸ he, hy_eq ▸ .refl⟩
    · obtain ⟨d, hdE, hdr⟩ := ih hux_eq
      by_cases he_eq : e = dirBond u d
      · exfalso; subst he_eq
        have hpair := dirBond_endpoints u d; rw [hend] at hpair
        have hy_mem : y ∈ ({u, dirNeighbor u d} : Finset (Site L)) := by rw [← hpair]; simp
        have hx_mem : x ∈ ({u, dirNeighbor u d} : Finset (Site L)) := by rw [← hpair]; simp
        have hx_eq : x = dirNeighbor u d := (Finset.mem_insert.mp hx_mem).resolve_left (Ne.symm hux_eq) |> Finset.mem_singleton.mp
        have hxy_ne : x ≠ y := by
          intro h; rw [h, Finset.pair_eq_singleton] at hend
          have := bondEndpoints_card hL (dirBond u d); rw [hend, Finset.card_singleton] at this; omega
        have hy_eq : y = u := by
          rcases Finset.mem_insert.mp hy_mem with h | h
          · exact h
          · exact absurd (hx_eq.trans (Finset.mem_singleton.mp h).symm) hxy_ne
        exact hne hy_eq.symm
      · exact ⟨d, hdE, hdr.tail ⟨e, Finset.mem_erase.mpr ⟨he_eq, he⟩, hend⟩⟩

lemma encodeB_spec (hL : 3 ≤ L) {T_amb : Finset (Bond L)} {x₀ : Site L}
    (hT_amb : IsTreeExt {x₀} T_amb) :
    ∀ (n : ℕ) (u : Site L) (d_in : Dir),
      dirBond u d_in ∈ T_amb →
      letI := Classical.decPred (Reach (T_amb.erase (dirBond u d_in)) u)
      let S := Finset.univ.filter fun w : Site L => Reach (T_amb.erase (dirBond u d_in)) u w
      let T := T_amb.filter fun e => bondEndpoints e ⊆ S
      T.card ≤ n →
      decodeB u d_in (encodeB T_amb u d_in n) = T ∧
        (encodeB T_amb u d_in n).edges = T.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro u d_in hb S T hcard
    have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨by rw [hTe]; simp [encodeB, decodeB], by rw [hTe]; simp [encodeB, BTree.edges]⟩
  | succ n ih =>
    intro u d_in hb S T hcard
    set b := dirBond u d_in
    set p := dirNeighbor u d_in
    have hpS : p ∉ S := reach_cut_disjoint hL hT_amb hb (dirBond_endpoints u d_in)
    have hpart_i : ∀ i : Fin 5,
        let d := otherDirOfFin5 d_in i
        let bi := dirBond u d
        let vi := dirNeighbor u d
        let Si := Finset.univ.filter fun w : Site L => Reach (T_amb.erase bi) vi w
        let Ti := T_amb.filter fun e => bondEndpoints e ⊆ Si
        bi ∈ T_amb →
        (u ∉ Si ∧ Si ⊆ S ∧ bi ∈ T ∧ Ti ⊆ T.erase bi ∧ Ti.card ≤ n ∧
          decodeB vi d.opp (encodeB T_amb vi d.opp n) = Ti ∧
          (encodeB T_amb vi d.opp n).edges = Ti.card) := by
      intro i d bi vi Si Ti hbi
      have hbi_ne_b : bi ≠ b := fun he => otherDirOfFin5_ne d_in i (dirBond_injective hL u he)
      have huSi : u ∉ Si := reach_cut_disjoint hL hT_amb hbi
        (by rw [dirBond_endpoints]; ext z; dsimp only [vi]; simp [or_comm])
      have hSi_sub_S : Si ⊆ S := by
        intro w hw
        simp only [Si, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hav := reach_avoid_parent_edge hL (E := T_amb) (b := b) (b' := bi)
          (u := u) (v := vi) (w := w)
          (by rw [dirBond_endpoints]; simp)
          (by simpa [Si] using huSi) hw
        have hstep : Reach (T_amb.erase b) u vi :=
          .single ⟨bi, Finset.mem_erase.mpr ⟨hbi_ne_b, hbi⟩, dirBond_endpoints u d⟩
        exact hstep.trans (hav.mono (Finset.erase_subset bi _))
      have hbi_T : bi ∈ T := Finset.mem_filter.mpr
        ⟨hbi, reach_closed_edge hL hbi hbi_ne_b (by rw [dirBond_endpoints]; simp) .refl⟩
      have hTi_sub : Ti ⊆ T.erase bi := fun e he => by
        have ⟨heA, hsub⟩ := Finset.mem_filter.mp he
        exact Finset.mem_erase.mpr
          ⟨fun heq => huSi (by rw [heq] at hsub; exact hsub (by rw [dirBond_endpoints]; simp)),
           Finset.mem_filter.mpr ⟨heA, Finset.Subset.trans hsub hSi_sub_S⟩⟩
      have hTi_card : Ti.card ≤ n := by
        have := Finset.card_le_card hTi_sub
        have := Finset.card_erase_lt_of_mem hbi_T
        omega
      have hbi_opp : dirBond vi d.opp ∈ T_amb := by rwa [dirBond_opp u d]
      have hih := ih vi d.opp hbi_opp
      have hSi_eq : ∀ P, @Finset.filter (Site L) (Reach (T_amb.erase (dirBond vi d.opp)) vi) P Finset.univ = Si := fun _ => by
        ext w; simp only [Si, bi, Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [vi]; rw [dirBond_opp]
      rw [hSi_eq _] at hih
      obtain ⟨hdec, hedg⟩ := hih hTi_card
      exact ⟨huSi, hSi_sub_S, hbi_T, hTi_sub, hTi_card, hdec, hedg⟩
    let Fi : Fin 5 → Finset (Bond L) := fun i =>
      let d := otherDirOfFin5 d_in i
      let bi := dirBond u d
      let vi := dirNeighbor u d
      let Si := Finset.univ.filter fun w : Site L => Reach (T_amb.erase bi) vi w
      let Ti := T_amb.filter fun e => bondEndpoints e ⊆ Si
      if bi ∈ T_amb then insert bi Ti else ∅
    have hdisj_Fi : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint Fi := by
      intro i₁ _ i₂ _ hne
      simp only [Finset.disjoint_left, Fi]
      split_ifs with h1 h2
      · obtain ⟨hu1, hS1, _, _, _, _, _⟩ := hpart_i i₁ h1
        obtain ⟨hu2, hS2, _, _, _, _, _⟩ := hpart_i i₂ h2
        set d1 := otherDirOfFin5 d_in i₁; set d2 := otherDirOfFin5 d_in i₂
        set b1 := dirBond u d1; set b2 := dirBond u d2
        set v1 := dirNeighbor u d1; set v2 := dirNeighbor u d2
        have hd_ne : d1 ≠ d2 := fun he => hne ((otherDir_equiv_fin5 d_in).symm.injective (Subtype.ext he))
        have hb_ne : b1 ≠ b2 := fun he => hd_ne (dirBond_injective hL u he)
        have hS_disj : ∀ w, Reach (T_amb.erase b1) v1 w → ¬ Reach (T_amb.erase b2) v2 w := by
          intro w hw1 hw2
          have hav := reach_avoid_parent_edge hL (E := T_amb) (b := b1) (b' := b2)
            (u := u) (v := v2) (w := w)
            (by rw [dirBond_endpoints]; simp)
            (by simpa using hu2) hw2
          have hw_to_v2 : Reach (T_amb.erase b1) w v2 :=
            (hav.mono (Finset.erase_subset b2 _)).symm
          have hv2_to_u : Reach (T_amb.erase b1) v2 u :=
            Relation.ReflTransGen.single ⟨b2, Finset.mem_erase.mpr ⟨hb_ne.symm, h2⟩, by dsimp only [b2, v2]; rw [dirBond_endpoints]; ext z; simp [or_comm]⟩
          exact hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw1.trans hw_to_v2).trans hv2_to_u⟩)
        intro e he1 he2
        simp only [Finset.mem_insert, Finset.mem_filter] at he1 he2
        rcases he1 with he1 | ⟨_, hsub1⟩ <;> rcases he2 with he2 | ⟨_, hsub2⟩
        · exact hb_ne (he1.symm.trans he2)
        · rw [he1] at hsub2; exact hu2 (hsub2 (by rw [dirBond_endpoints]; simp))
        · rw [he2] at hsub1; exact hu1 (hsub1 (by rw [dirBond_endpoints]; simp))
        · obtain ⟨w, hw⟩ : (bondEndpoints e).Nonempty :=
            Finset.card_pos.mp (by rw [bondEndpoints_card hL e]; omega)
          have hw1 := (Finset.mem_filter.mp (hsub1 hw)).2
          have hw2 := (Finset.mem_filter.mp (hsub2 hw)).2
          exact hS_disj w hw1 hw2
      · intro e _ h; exact absurd h (Finset.notMem_empty _)
      · intro e h _; exact absurd h (Finset.notMem_empty _)
      · intro e h _; exact absurd h (Finset.notMem_empty _)
    have hT_eq : Finset.univ.biUnion Fi = T := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fi]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi with hbi
        · obtain ⟨_, _, hbiT, hTi_sub, _, _, _⟩ := hpart_i i hbi
          rcases Finset.mem_insert.mp hi with rfl | heTi
          · exact hbiT
          · exact Finset.mem_of_mem_erase (hTi_sub heTi)
        · exact absurd hi (Finset.notMem_empty _)
      · intro heT
        have ⟨heA, hsub⟩ := Finset.mem_filter.mp heT
        have hne_b : e ≠ b := fun heq => hpS (by rw [heq] at hsub; exact hsub (by dsimp only [b, p]; rw [dirBond_endpoints]; simp))
        obtain ⟨w, hw⟩ : (bondEndpoints e).Nonempty :=
          Finset.card_pos.mp (by rw [bondEndpoints_card hL e]; omega)
        have hruw : Reach (T_amb.erase b) u w := (Finset.mem_filter.mp (hsub hw)).2
        by_cases hwu : w = u
        · subst hwu
          obtain ⟨d, hd⟩ := exists_dirBond_of_mem_endpoints hw
          have hd_ne : d ≠ d_in := fun h => hne_b (by rw [← hd, h])
          obtain ⟨i, hi⟩ := mem_range_otherDirOfFin5 hd_ne
          refine ⟨i, ?_⟩
          rw [if_pos (by rwa [hi, hd])]; simp [hi, hd]
        · obtain ⟨d, hd_er, hd_r⟩ := reach_step_first hL hruw (Ne.symm hwu)
          have hdA : dirBond u d ∈ T_amb := Finset.mem_of_mem_erase hd_er
          have hd_ne : d ≠ d_in := fun h => (Finset.notMem_erase b T_amb) (by rw [h] at hd_er; exact hd_er)
          obtain ⟨i, hi⟩ := mem_range_otherDirOfFin5 hd_ne
          refine ⟨i, ?_⟩
          rw [if_pos (by rwa [hi])]
          by_cases he_bi : e = dirBond u d
          · simp [hi, he_bi]
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heA, ?_⟩)
            have hr_w : Reach (T_amb.erase (dirBond u d)) (dirNeighbor u d) w :=
              Reach.mono (fun e' he' => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1,
                Finset.mem_of_mem_erase (Finset.mem_erase.mp he').2⟩) hd_r
            simpa [hi] using reach_closed_edge hL heA he_bi hw hr_w
    constructor
    · simp only [encodeB, decodeB]
      conv_rhs => rw [← hT_eq]
      refine Finset.biUnion_congr rfl fun i _ => ?_
      dsimp only [Fi]
      by_cases hbi : dirBond u (otherDirOfFin5 d_in i) ∈ T_amb
      · simp only [if_pos hbi]; rw [(hpart_i i hbi).2.2.2.2.2.1]
      · simp only [if_neg hbi]
    · simp only [encodeB, BTree.edges]
      conv_rhs => rw [← hT_eq, Finset.card_biUnion hdisj_Fi]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Fi]
      by_cases hbi : dirBond u (otherDirOfFin5 d_in i) ∈ T_amb
      · simp only [if_pos hbi]
        obtain ⟨huSi, _, _, _, _, _, hedg⟩ := hpart_i i hbi
        have hnotm : dirBond u (otherDirOfFin5 d_in i) ∉ T_amb.filter (fun e => bondEndpoints e ⊆ Finset.univ.filter fun w => Reach (T_amb.erase (dirBond u (otherDirOfFin5 d_in i))) (dirNeighbor u (otherDirOfFin5 d_in i)) w) := fun hm => huSi ((Finset.mem_filter.mp hm).2 (by rw [dirBond_endpoints]; simp))
        rw [hedg, Finset.card_insert_of_notMem hnotm]; ring
      · simp only [if_neg hbi, Finset.card_empty]


lemma encodeR_spec (hL : 3 ≤ L) {T : Finset (Bond L)} {x₀ : Site L}
    (hT : IsTreeExt {x₀} T) (n : ℕ) (hcard : T.card ≤ n) :
    decodeR x₀ (encodeR T x₀ n) = T ∧ (encodeR T x₀ n).edges = T.card := by
  classical
  have hpart_i : ∀ i : Fin 6,
      let d := dirOfFin6 i
      let bi := dirBond x₀ d
      let vi := dirNeighbor x₀ d
      let Si := Finset.univ.filter fun w : Site L => Reach (T.erase bi) vi w
      let Ti := T.filter fun e => bondEndpoints e ⊆ Si
      bi ∈ T →
      (x₀ ∉ Si ∧ Ti ⊆ T.erase bi ∧ Ti.card ≤ n ∧
        decodeB vi d.opp (encodeB T vi d.opp n) = Ti ∧
        (encodeB T vi d.opp n).edges = Ti.card) := by
    intro i d bi vi Si Ti hbi
    have hxSi : x₀ ∉ Si := reach_cut_disjoint hL hT hbi
      (by rw [dirBond_endpoints]; ext z; dsimp only [vi]; simp [or_comm])
    have hTi_sub : Ti ⊆ T.erase bi := fun e he => by
      have ⟨heT, hsub⟩ := Finset.mem_filter.mp he
      exact Finset.mem_erase.mpr
        ⟨fun heq => hxSi (by rw [heq] at hsub; exact hsub (by rw [dirBond_endpoints]; simp)), heT⟩
    have hTi_card : Ti.card ≤ n := by
      have := Finset.card_le_card hTi_sub
      have := Finset.card_erase_lt_of_mem hbi
      omega
    have hbi_opp : dirBond vi d.opp ∈ T := by rwa [dirBond_opp x₀ d]
    have hsp := encodeB_spec hL hT n vi d.opp hbi_opp
    have hSi_eq : ∀ P, @Finset.filter (Site L) (Reach (T.erase (dirBond vi d.opp)) vi) P Finset.univ = Si := fun _ => by
      ext w; simp only [Si, bi, Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [vi]; rw [dirBond_opp]
    rw [hSi_eq _] at hsp
    obtain ⟨hdec, hedg⟩ := hsp hTi_card
    exact ⟨hxSi, hTi_sub, hTi_card, hdec, hedg⟩
  let Fi : Fin 6 → Finset (Bond L) := fun i =>
    let d := dirOfFin6 i
    let bi := dirBond x₀ d
    let vi := dirNeighbor x₀ d
    let Si := Finset.univ.filter fun w : Site L => Reach (T.erase bi) vi w
    let Ti := T.filter fun e => bondEndpoints e ⊆ Si
    if bi ∈ T then insert bi Ti else ∅
  have hdisj_Fi : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint Fi := by
    intro i₁ _ i₂ _ hne
    simp only [Finset.disjoint_left, Fi]
    split_ifs with h1 h2
    · obtain ⟨hx1, _, _, _, _⟩ := hpart_i i₁ h1
      obtain ⟨hx2, _, _, _, _⟩ := hpart_i i₂ h2
      set d1 := dirOfFin6 i₁; set d2 := dirOfFin6 i₂
      set b1 := dirBond x₀ d1; set b2 := dirBond x₀ d2
      set v1 := dirNeighbor x₀ d1; set v2 := dirNeighbor x₀ d2
      have hd_ne : d1 ≠ d2 := fun he => hne (dir_equiv_fin6.symm.injective he)
      have hb_ne : b1 ≠ b2 := fun he => hd_ne (dirBond_injective hL x₀ he)
      have hS_disj : ∀ w, Reach (T.erase b1) v1 w → ¬ Reach (T.erase b2) v2 w := by
        intro w hw1 hw2
        have hav := reach_avoid_parent_edge hL (E := T) (b := b1) (b' := b2)
          (u := x₀) (v := v2) (w := w) (by rw [dirBond_endpoints]; simp) (by simpa using hx2) hw2
        have hv2_to_x0 : Reach (T.erase b1) v2 x₀ :=
          Relation.ReflTransGen.single ⟨b2, Finset.mem_erase.mpr ⟨hb_ne.symm, h2⟩, by dsimp only [b2, v2]; rw [dirBond_endpoints]; ext z; simp [or_comm]⟩
        exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hw1.trans (hav.mono (Finset.erase_subset b2 _)).symm).trans hv2_to_x0⟩)
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_filter] at he1 he2
      rcases he1 with he1 | ⟨_, hsub1⟩ <;> rcases he2 with he2 | ⟨_, hsub2⟩
      · exact hb_ne (he1.symm.trans he2)
      · rw [he1] at hsub2; exact hx2 (hsub2 (by rw [dirBond_endpoints]; simp))
      · rw [he2] at hsub1; exact hx1 (hsub1 (by rw [dirBond_endpoints]; simp))
      · obtain ⟨w, hw⟩ : (bondEndpoints e).Nonempty :=
          Finset.card_pos.mp (by rw [bondEndpoints_card hL e]; omega)
        exact hS_disj w (Finset.mem_filter.mp (hsub1 hw)).2 (Finset.mem_filter.mp (hsub2 hw)).2
    · intro _ _ h; exact absurd h (Finset.notMem_empty _)
    · intro _ h _; exact absurd h (Finset.notMem_empty _)
    · intro _ h _; exact absurd h (Finset.notMem_empty _)
  have hT_eq : Finset.univ.biUnion Fi = T := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fi]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hbi
      · rcases Finset.mem_insert.mp hi with rfl | heTi
        · exact hbi
        · exact (Finset.mem_filter.mp heTi).1
      · exact absurd hi (Finset.notMem_empty _)
    · intro heT
      have hv_eq := verts_eq_treeVerts hT.choose_spec
      have hreach_e : ∃ w ∈ bondEndpoints e, Reach T x₀ w := by
        obtain ⟨w, hw⟩ : (bondEndpoints e).Nonempty :=
          Finset.card_pos.mp (by rw [bondEndpoints_card hL e]; omega)
        refine ⟨w, hw, ?_⟩
        have hmem_v : w ∈ verts {x₀} hT.choose := by
          rw [hv_eq]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heT, hw⟩)
        have hrec : ∀ {R : Finset (Site L)} {T' : Finset (Bond L)} {s : List (Bond L)},
            IsValidOrder R T' s → ∀ z ∈ verts R s, ∃ r ∈ R, Reach T' r z := by
          intro R T' s hs
          induction s generalizing R T' with
          | nil => intro z hz; exact ⟨z, hz, .refl⟩
          | cons c cs ih =>
            intro z hz; rw [verts_cons] at hz
            obtain ⟨y, hy, hry⟩ := ih hs.2.2 z hz
            have hry' : Reach T' y z := hry.mono (Finset.erase_subset c T')
            rcases Finset.mem_union.mp hy with hyR | hyc
            · exact ⟨y, hyR, hry'⟩
            · obtain ⟨a, ha, b, hb, haR, hbR⟩ := hs.2.1
              have hp : bondEndpoints c = {a, b} := by
                have hsub : {a, b} ⊆ bondEndpoints c := by
                  intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hsub
                  (by rw [bondEndpoints_card hL c, Finset.card_pair (fun h => hbR (by rwa [← h]))])).symm
              rw [hp] at hyc
              rcases Finset.mem_insert.mp hyc with rfl | hyb
              · exact ⟨y, haR, hry'⟩
              · rw [Finset.mem_singleton.mp hyb] at hry'
                exact ⟨a, haR, (Relation.ReflTransGen.single ⟨c, hs.1, hp⟩).trans hry'⟩
        obtain ⟨r, hr, hrr⟩ := hrec hT.choose_spec w hmem_v
        rw [Finset.mem_singleton.mp hr] at hrr; exact hrr
      obtain ⟨w, hw, hrw⟩ := hreach_e
      by_cases hwx : w = x₀
      · subst hwx
        obtain ⟨d, hd⟩ := exists_dirBond_of_mem_endpoints hw
        refine ⟨dir_equiv_fin6 d, ?_⟩
        simp only [dirOfFin6, Equiv.symm_apply_apply]
        rw [if_pos (by rwa [hd])]; simp [hd]
      · obtain ⟨d, hdT, hdr⟩ := reach_step_first hL hrw (Ne.symm hwx)
        refine ⟨dir_equiv_fin6 d, ?_⟩
        simp only [dirOfFin6, Equiv.symm_apply_apply]
        rw [if_pos hdT]
        by_cases he_bi : e = dirBond x₀ d
        · simp [he_bi]
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨heT, reach_closed_edge hL heT he_bi hw hdr⟩)
  constructor
  · simp only [encodeR, decodeR]; conv_rhs => rw [← hT_eq]
    refine Finset.biUnion_congr rfl fun i _ => ?_
    dsimp only [Fi]
    by_cases hbi : dirBond x₀ (dirOfFin6 i) ∈ T
    · simp only [if_pos hbi]; rw [(hpart_i i hbi).2.2.2.1]
    · simp only [if_neg hbi]
  · simp only [encodeR, RTree.edges]
    conv_rhs => rw [← hT_eq, Finset.card_biUnion hdisj_Fi]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Fi]
    by_cases hbi : dirBond x₀ (dirOfFin6 i) ∈ T
    · simp only [if_pos hbi]
      obtain ⟨hxSi, _, _, _, hedg⟩ := hpart_i i hbi
      have hnotm : dirBond x₀ (dirOfFin6 i) ∉ T.filter (fun e => bondEndpoints e ⊆ Finset.univ.filter fun w => Reach (T.erase (dirBond x₀ (dirOfFin6 i))) (dirNeighbor x₀ (dirOfFin6 i)) w) := fun hm => hxSi ((Finset.mem_filter.mp hm).2 (by rw [dirBond_endpoints]; simp))
      rw [hedg, Finset.card_insert_of_notMem hnotm]; ring
    · simp only [if_neg hbi, Finset.card_empty]

lemma exp_three_div_28_le : Real.exp (3 / 28 : ℝ) ≤ 1114 / 1000 := by
  have hb := Real.exp_bound (x := (3 / 28 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, (3 / 28 : ℝ) ^ m / m.factorial) +
      |(3 / 28 : ℝ)| ^ 5 * ((5 + 1 : ℝ) / ((5 : ℕ).factorial * 5)) ≤ 1114 / 1000 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  linarith [(abs_le.mp hb).2]

lemma critical_margin_le :
    (51 / 50 : ℝ) * ((1 / 14 : ℝ) * Real.exp (3 / 28 : ℝ)) ≤ 256 / 3125 := by
  linarith [exp_three_div_28_le]

lemma one_add_quad_le_pow (k : ℕ) :
    1 + (k : ℝ) / 50 + (k : ℝ) * ((k : ℝ) - 1) / 5000 ≤ (51 / 50 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]; push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 51 / 50)
    have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ k' => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k']
    nlinarith

lemma sq_succ_le_pow (k : ℕ) :
    ((k + 1 : ℝ)) ^ 2 ≤ 100000 * (51 / 50 : ℝ) ^ k := by
  have h := one_add_quad_le_pow k
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | hge2
    · norm_num
    · have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge2
      nlinarith

lemma sum_treeExt_sq_le (hL : 3 ≤ L) (x₀ : Site L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : (51 / 50 : ℝ) * α ≤ 256 / 3125) :
    letI := Classical.decPred (IsTreeExt {x₀})
    ∑ T ∈ (Finset.univ : Finset (Finset (Bond L))).filter (IsTreeExt {x₀}),
      ((T.card + 1 : ℕ) : ℝ) ^ 2 * α ^ T.card ≤ 400000 := by
  classical
  let S := (Finset.univ : Finset (Finset (Bond L))).filter (IsTreeExt {x₀})
  set n := Fintype.card (Site L)
  have hcard_le : ∀ T ∈ S, T.card ≤ n := fun T hT => by
    have hv := treeVerts_card_le hL (Finset.mem_filter.mp hT).2
    have hle := Finset.card_le_univ (treeVerts x₀ T)
    omega
  calc ∑ T ∈ S, ((T.card + 1 : ℕ) : ℝ) ^ 2 * α ^ T.card
      ≤ ∑ T ∈ S, 100000 * ((51 / 50 : ℝ) * α) ^ T.card := by
        refine Finset.sum_le_sum fun T _ => ?_
        have hsq := sq_succ_le_pow T.card
        rw [mul_pow]
        have : ((T.card + 1 : ℕ) : ℝ) ^ 2 = ((T.card : ℝ) + 1) ^ 2 := by push_cast; rfl
        rw [this]
        nlinarith [pow_nonneg hα0 T.card]
    _ = 100000 * ∑ T ∈ S, ((51 / 50 : ℝ) * α) ^ T.card := (Finset.mul_sum ..).symm
    _ ≤ 100000 * ∑ t : RTree n, ((51 / 50 : ℝ) * α) ^ t.edges := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc ∑ T ∈ S, ((51 / 50 : ℝ) * α) ^ T.card
            = ∑ t ∈ S.image (fun T => encodeR T x₀ n), ((51 / 50 : ℝ) * α) ^ t.edges := by
              rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
                have d1 := (encodeR_spec hL (Finset.mem_filter.mp hT₁).2 n (hcard_le T₁ hT₁)).1
                have d2 := (encodeR_spec hL (Finset.mem_filter.mp hT₂).2 n (hcard_le T₂ hT₂)).1
                rw [← d1, ← d2, heq])]
              refine Finset.sum_congr rfl fun T hT => by
                rw [(encodeR_spec hL (Finset.mem_filter.mp hT).2 n (hcard_le T hT)).2]
          _ ≤ ∑ t : RTree n, ((51 / 50 : ℝ) * α) ^ t.edges :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => pow_nonneg (by nlinarith) _)
    _ ≤ 100000 * (15625 / 4096) :=
        mul_le_mul_of_nonneg_left (sum_RTree_edges_le (by nlinarith) hα1 n) (by norm_num)
    _ ≤ 400000 := by norm_num

lemma sum_treeExt_lin_le (hL : 3 ≤ L) (x₀ : Site L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : (51 / 50 : ℝ) * α ≤ 256 / 3125) :
    letI := Classical.decPred (IsTreeExt {x₀})
    ∑ T ∈ (Finset.univ : Finset (Finset (Bond L))).filter (IsTreeExt {x₀}),
      ((T.card + 1 : ℕ) : ℝ) * α ^ T.card ≤ 400000 := by
  classical
  refine le_trans (Finset.sum_le_sum fun T _ => ?_) (sum_treeExt_sq_le hL x₀ hα0 hα1)
  have h1 : (1 : ℝ) ≤ ((T.card + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T.card
  have hsq : ((T.card + 1 : ℕ) : ℝ) ≤ ((T.card + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hα0 T.card)

end TreeCount

/-! ## Section 7: Schur Row-Sum Bound and Main Theorem -/

section MainProof

lemma sector_nonempty (L m : ℕ) [NeZero L] (hm : m ≤ L ^ 3) :
    Nonempty (Sector L (2 * m)) := by
  have hcard : 2 * m ≤ (Finset.univ : Finset (Mode L)).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Finset.card_fin, Fintype.card_fin]
    omega
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨⟨s, hs⟩⟩

lemma card_pairs_in_sets {L : ℕ} [NeZero L] (S₁ S₂ : Finset (Site L)) :
    ((Finset.univ : Finset (ModePair L)).filter
      fun q => (q.val.1.1 ∈ S₁ ∧ q.val.2.1 ∈ S₂) ∨ (q.val.1.1 ∈ S₂ ∧ q.val.2.1 ∈ S₁)).card ≤
      8 * S₁.card * S₂.card := by
  let M1 := S₁ ×ˢ (Finset.univ : Finset (Fin 2))
  let M2 := S₂ ×ˢ (Finset.univ : Finset (Fin 2))
  have hsub : ((Finset.univ : Finset (ModePair L)).filter
      fun q => (q.val.1.1 ∈ S₁ ∧ q.val.2.1 ∈ S₂) ∨ (q.val.1.1 ∈ S₂ ∧ q.val.2.1 ∈ S₁)).image Subtype.val ⊆
      (M1 ×ˢ M2) ∪ (M2 ×ˢ M1) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_union, Finset.mem_product, M1, M2, Finset.mem_univ, and_true]
    exact hq
  calc _ = (((Finset.univ : Finset (ModePair L)).filter _).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((M1 ×ˢ M2) ∪ (M2 ×ˢ M1)).card := Finset.card_le_card hsub
    _ ≤ (M1 ×ˢ M2).card + (M2 ×ˢ M1).card := Finset.card_union_le _ _
    _ = 8 * S₁.card * S₂.card := by simp [M1, M2, Finset.card_product]; ring

lemma card_pairs_in_set {L : ℕ} [NeZero L] (S : Finset (Site L)) :
    ((Finset.univ : Finset (ModePair L)).filter
      fun q => q.val.1.1 ∈ S ∧ q.val.2.1 ∈ S).card ≤ 4 * S.card * S.card := by
  let M := S ×ˢ (Finset.univ : Finset (Fin 2))
  have hsub : ((Finset.univ : Finset (ModePair L)).filter
      fun q => q.val.1.1 ∈ S ∧ q.val.2.1 ∈ S).image Subtype.val ⊆ M ×ˢ M := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_product, M, Finset.mem_univ, and_true]
    exact hq
  calc _ = (((Finset.univ : Finset (ModePair L)).filter _).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (M ×ˢ M).card := Finset.card_le_card hsub
    _ = 4 * S.card * S.card := by simp [M, Finset.card_product]; ring

set_option maxHeartbeats 800000 in
lemma row_sum_pair_bound (L : ℕ) [NeZero L] (hL : 3 ≤ L) (m : ℕ) (hm : m ≤ L ^ 3)
    (t β : ℝ) (hβ : 0 < β) (hβt : β * |t| ≤ 1 / 28)
    (V : Matrix (Sector L (2 * m)) (Sector L (2 * m)) ℂ)
    (hV : V.IsHermitian) (hVc : ConservesSiteCharge V)
    (p : ModePair L) :
    let H := ham V t (fun _ => 1)
    let W := NormedSpace.exp ((-β) • H)
    let Z := (Matrix.trace W).re
    ∑ q : ModePair L, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤ (10 : ℝ) ^ 13 := by
  classical
  haveI : Nonempty (Sector L (2 * m)) := sector_nonempty L m hm
  intro H W Z
  have hβH : (β • H).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, show star β = β from rfl, (ham_isHermitian hV t _).eq]
  have hZpos : 0 < Z := by
    change 0 < (Matrix.trace (NormedSpace.exp ((-β) • H))).re
    rw [show (-β) • H = -(β • H) by simp [neg_smul]]
    exact trace_exp_neg_pos hβH
  set α : ℝ := 2 * β * |t| * Real.exp (3 * β * |t|)
  set e3 : ℝ := Real.exp (3 * β * |t|)
  have he3_pos : 0 < e3 := Real.exp_pos _
  have he3_le : e3 ≤ 2 := by
    have h1 := Real.exp_le_exp.mpr (show 3 * β * |t| ≤ 3 / 28 by linarith)
    linarith [exp_three_div_28_le]
  have hα0 : 0 ≤ α := by positivity
  have hα1 : (51 / 50 : ℝ) * α ≤ 256 / 3125 := by
    have h1 : α ≤ (1 / 14 : ℝ) * Real.exp (3 / 28 : ℝ) := by
      have ha : 2 * β * |t| ≤ 1 / 14 := by linarith
      have hb : Real.exp (3 * β * |t|) ≤ Real.exp (3 / 28 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul ha hb (Real.exp_pos _).le (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) critical_margin_le
  -- Fundamental bound on `‖Γ p q‖` for any single `q`
  have hgam_eq : ∀ q : ModePair L,
      ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ =
        ‖Matrix.trace (pairOp p q * toAux β H 0 [])‖ / Z := fun q => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
    congr 2; simp [toAux, W]
  have hgam_le_one : ∀ q : ModePair L, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤ 1 := fun q => by
    rw [hgam_eq q, div_le_one hZpos]
    have h := norm_trace_toAux_le hβ (ham_isHermitian hV t (fun _ => 1)) (opNormLe_pairOp p q) (ins := [])
      (by simp [InsSorted]) (by simp [InsNormLe])
    simpa [insNormProd, W, Z] using h
  -- Single-cluster bound: if `q` has `pairCharge p q x₀ ≠ 0` and only one other site `y` has nonzero charge
  have hsingle_bound : ∀ (q : ModePair L) (x y : Site L),
      (∀ X : Finset (Site L), y ∉ X → x ∈ X → ∑ z ∈ X, pairCharge p q z ≠ 0) →
      ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤
        e3 * ∑ T ∈ (Finset.univ : Finset (Finset (Bond L))).filter
          (fun T => IsTreeExt {x} T ∧ y ∈ treeVerts x T), α ^ T.card := by
    intro q x y hne_q
    rw [hgam_eq q, div_le_iff₀ hZpos]
    have hexp := expand_cluster hL hV hVc hβ (pairOp_charge_shift p q)
      ∅ (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      (fun b hc => by obtain ⟨u, _, _, _, hu, _⟩ := hc; exact absurd hu (Finset.notMem_empty u))
      (fun _ _ => rfl) x (Finset.notMem_empty x)
      (fun X => y ∈ X)
      (fun X _ hx hnot => hne_q X hnot hx)
      (fun seq => e3 * Real.exp (3 * β * |t| * (seq.length : ℝ)) * Z)
      (fun _ => by positivity)
      (fun seq ins hval _ _ hs hn _ s hs_in => by
        have htr := norm_trace_toAux_le hβ (ham_isHermitian hV t (stoppedW ∅ (fun _ => 1) {x} seq s)) (opNormLe_pairOp p q) hs hn
        have hpb := partition_bound hL hV hVc (t := t) hβ (verts {x} seq) ∅
          (Finset.disjoint_empty_right _)
          (stoppedW ∅ (fun _ => 1) {x} seq s)
          (stoppedW_range (fun _ => ⟨zero_le_one, le_rfl⟩) {x} seq hs_in)
          (fun b hcr => by simp [stoppedW, hcr])
          (fun b hcr => by obtain ⟨u, _, _, _, hu, _⟩ := hcr; exact absurd hu (Finset.notMem_empty u))
          (fun b hd => by
            have hd' : Disjoint (bondEndpoints b) (verts {x} seq) := by simpa using hd
            have hnc : ¬ crosses (verts {x} seq) b := by
              rintro ⟨u, hu, _, _, huX, _⟩; exact Finset.disjoint_left.mp hd' hu huX
            simp only [stoppedW, if_neg hnc]
            exact activeW_of_disjoint (fun _ _ => rfl) {x} seq s (by simpa using hd'))
        have hc : (verts {x} seq).card = seq.length + 1 := by
          rw [verts_eq_treeVerts hval, treeVerts_card_le hL ⟨seq, hval⟩, hval.length_eq_card]
        simp only [Finset.card_empty, add_zero, hc] at hpb
        have he_eq : Real.exp (3 * β * |t| * ((seq.length + 1 : ℕ) : ℝ)) =
            e3 * Real.exp (3 * β * |t| * (seq.length : ℝ)) := by
          push_cast; rw [show 3 * β * |t| * ((seq.length : ℝ) + 1) =
            3 * β * |t| + 3 * β * |t| * (seq.length : ℝ) by ring, Real.exp_add]
        rw [he_eq] at hpb
        calc ‖Matrix.trace (pairOp p q * toAux β _ 0 ins)‖
            ≤ 1 * insNormProd ins * _ := htr
          _ ≤ insNormProd ins * (e3 * Real.exp (3 * β * |t| * (seq.length : ℝ)) * Z) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hpb (insNormProd_nonneg hn))
      (Fintype.card (Site L)) [] []
      (Finset.card_le_univ _) (by simp [IsValidOrder]) (Finset.disjoint_empty_right _)
      (by simp [InsSorted]) (fun _ h => by cases h) (fun _ h => by cases h)
    have hact_nil : activeW ∅ (fun _ => 1) {x} [] Fin.elim0 = fun _ => 1 := by
      ext b; simp [activeW]
    simp only [List.length_nil, iterInt, seqMono, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul, insNormProd, List.map_nil, List.prod_nil, hact_nil] at hexp
    have hts := stopSum_nil_le_treeSum hL ∅ x (fun X => y ∈ X) (by positivity : 0 ≤ 2 * β * |t|)
      (fun X => e3 * Real.exp (3 * β * |t| * ((X.card - 1 : ℕ) : ℝ)) * Z)
      (fun _ => by positivity)
      (fun T => e3 * Real.exp (3 * β * |t| * (T.card : ℝ)) * Z)
      (fun T hT => by rw [treeVerts_card_le hL hT]; simp)
    have hmatch : stopSum ∅ x (fun X => y ∈ X) (2 * β * |t|)
        (fun seq => e3 * Real.exp (3 * β * |t| * (seq.length : ℝ)) * Z) [] =
      stopSum ∅ x (fun X => y ∈ X) (2 * β * |t|)
        (fun seq => e3 * Real.exp (3 * β * |t| * (((verts {x} seq).card - 1 : ℕ) : ℝ)) * Z) [] := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsStopExt] at hr
      have hc := hr.2.1.verts_card hL
      rw [hr.2.1.toFinset_eq, ← hr.2.1.length_eq_card, Finset.card_singleton] at hc
      dsimp only; rw [hc]; simp
    calc ‖Matrix.trace (pairOp p q * toAux β H 0 [])‖
        ≤ stopSum ∅ x (fun X => y ∈ X) (2 * β * |t|)
            (fun seq => e3 * Real.exp (3 * β * |t| * (seq.length : ℝ)) * Z) [] := hexp
      _ = _ := hmatch
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Finset (Bond L))).filter
            (fun T => IsTreeExt {x} T ∧ y ∈ treeVerts x T),
            (2 * β * |t|) ^ T.card * (e3 * Real.exp (3 * β * |t| * (T.card : ℝ)) * Z) := by convert hts
      _ = e3 * (∑ T ∈ (Finset.univ : Finset (Finset (Bond L))).filter
            (fun T => IsTreeExt {x} T ∧ y ∈ treeVerts x T), α ^ T.card) * Z := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => ?_
          have hpow : α ^ T.card = (2 * β * |t|) ^ T.card * Real.exp (3 * β * |t| * (T.card : ℝ)) := by
            simp only [α, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          rw [hpow]; ring
  -- Split `q : ModePair L` into the 4 exhaustive cases
  set x₀ := p.val.1.1
  set x₁ := p.val.2.1
  let cD := (Finset.univ : Finset (ModePair L)).filter fun q =>
    q.val.1.1 ∈ ({x₀, x₁} : Finset (Site L)) ∧ q.val.2.1 ∈ ({x₀, x₁} : Finset (Site L))
  let cA := (Finset.univ : Finset (ModePair L)).filter fun q =>
    ¬ (q.val.1.1 ∈ ({x₀, x₁} : Finset (Site L)) ∧ q.val.2.1 ∈ ({x₀, x₁} : Finset (Site L))) ∧
      x₁ ∈ ({q.val.1.1, q.val.2.1} : Finset (Site L))
  let cB := (Finset.univ : Finset (ModePair L)).filter fun q =>
    ¬ (q.val.1.1 ∈ ({x₀, x₁} : Finset (Site L)) ∧ q.val.2.1 ∈ ({x₀, x₁} : Finset (Site L))) ∧
      x₀ ∈ ({q.val.1.1, q.val.2.1} : Finset (Site L)) ∧
      x₁ ∉ ({q.val.1.1, q.val.2.1} : Finset (Site L))
  let cC := (Finset.univ : Finset (ModePair L)).filter fun q =>
    x₀ ∉ ({q.val.1.1, q.val.2.1} : Finset (Site L)) ∧
      x₁ ∉ ({q.val.1.1, q.val.2.1} : Finset (Site L))
  have hcover : (Finset.univ : Finset (ModePair L)) ⊆ cD ∪ cA ∪ cB ∪ cC := by
    intro q _
    by_cases hD : q.val.1.1 ∈ ({x₀, x₁} : Finset (Site L)) ∧ q.val.2.1 ∈ ({x₀, x₁} : Finset (Site L))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)))
    · by_cases h1 : x₁ ∈ ({q.val.1.1, q.val.2.1} : Finset (Site L))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD, h1⟩)))
      · by_cases h0 : x₀ ∈ ({q.val.1.1, q.val.2.1} : Finset (Site L))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD, h0, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩)
  have hsumD : ∑ q ∈ cD, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤ 16 := by
    calc ∑ q ∈ cD, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖
        ≤ ∑ _q ∈ cD, (1 : ℝ) := Finset.sum_le_sum fun q _ => hgam_le_one q
      _ = (cD.card : ℝ) := by simp
      _ ≤ 16 := by
          have hc := card_pairs_in_set ({x₀, x₁} : Finset (Site L))
          have h2 : ({x₀, x₁} : Finset (Site L)).card ≤ 2 := Finset.card_le_two
          have : cD.card ≤ 16 := by dsimp [cD] at *; nlinarith
          exact_mod_cast this
  have hsum_single_case : ∀ (S : Finset (ModePair L)) (a b : Site L),
      (∀ q ∈ S, ∃ y, ((q.val.1.1 = b ∧ q.val.2.1 = y) ∨ (q.val.2.1 = b ∧ q.val.1.1 = y)) ∧
        (∀ X : Finset (Site L), y ∉ X → a ∈ X → ∑ z ∈ X, pairCharge p q z ≠ 0)) →
      ∑ q ∈ S, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤ 8 * e3 * 400000 := by
    intro S a b hy
    let trees := (Finset.univ : Finset (Finset (Bond L))).filter (IsTreeExt {a})
    let matchQ : ModePair L → Finset (Bond L) → Prop := fun q T =>
      (q.val.1.1 ∈ treeVerts a T ∧ q.val.2.1 = b) ∨ (q.val.1.1 = b ∧ q.val.2.1 ∈ treeVerts a T)
    calc ∑ q ∈ S, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖
        ≤ ∑ q ∈ S, e3 * ∑ T ∈ trees.filter (matchQ q), α ^ T.card := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨y, hby, hne⟩ := hy q hq
          refine le_trans (hsingle_bound q a y hne) (mul_le_mul_of_nonneg_left ?_ he3_pos.le)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun _ _ _ => pow_nonneg hα0 _)
          simp only [trees, matchQ, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          refine ⟨hT.1, ?_⟩
          rcases hby with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2.symm ▸ hT.2⟩
          · exact Or.inl ⟨h2.symm ▸ hT.2, h1⟩
      _ = e3 * ∑ T ∈ trees, α ^ T.card * ((S.filter fun q => matchQ q T).card : ℝ) := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ e3 * ∑ T ∈ trees, 8 * (((T.card + 1 : ℕ) : ℝ) * α ^ T.card) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T hT => ?_) he3_pos.le
          have htree : IsTreeExt {a} T := (Finset.mem_filter.mp hT).2
          have hsub : S.filter (fun q => matchQ q T) ⊆
              (Finset.univ : Finset (ModePair L)).filter fun q =>
                (q.val.1.1 ∈ treeVerts a T ∧ q.val.2.1 ∈ ({b} : Finset (Site L))) ∨
                (q.val.1.1 ∈ ({b} : Finset (Site L)) ∧ q.val.2.1 ∈ treeVerts a T) := by
            intro q hq
            have hm := (Finset.mem_filter.mp hq).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact hm
          have hc := card_pairs_in_sets (treeVerts a T) {b}
          rw [treeVerts_card_le hL htree, Finset.card_singleton, mul_one] at hc
          have hle : ((S.filter fun q => matchQ q T).card : ℝ) ≤ 8 * ((T.card + 1 : ℕ) : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hsub) hc
          nlinarith [pow_nonneg hα0 T.card]
      _ = 8 * e3 * ∑ T ∈ trees, ((T.card + 1 : ℕ) : ℝ) * α ^ T.card := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 8 * e3 * 400000 :=
          mul_le_mul_of_nonneg_left (sum_treeExt_lin_le hL a hα0 hα1) (by positivity)
  have hsumA : ∑ q ∈ cA, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤ 8 * e3 * 400000 := by
    refine hsum_single_case cA x₀ x₁ fun q hq => ?_
    simp only [cA, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ⟨_, h1in⟩
    rcases h1in with h1q1 | h1q2
    · refine ⟨q.val.2.1, Or.inl ⟨h1q1.symm, rfl⟩, fun X hyX hx0X => ?_⟩
      have hq_sum : ∑ z ∈ X, pairCharge p q z =
          (if x₀ ∈ X then (1 : ℤ) else 0) + (if x₁ ∈ X then 1 else 0) -
          (if q.val.1.1 ∈ X then 1 else 0) - (if q.val.2.1 ∈ X then 1 else 0) := by
        simp only [pairCharge, x₀, x₁, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const_zero]
      rw [hq_sum, if_pos hx0X, ← h1q1, if_neg hyX]; omega
    · refine ⟨q.val.1.1, Or.inr ⟨h1q2.symm, rfl⟩, fun X hyX hx0X => ?_⟩
      have hq_sum : ∑ z ∈ X, pairCharge p q z =
          (if x₀ ∈ X then (1 : ℤ) else 0) + (if x₁ ∈ X then 1 else 0) -
          (if q.val.1.1 ∈ X then 1 else 0) - (if q.val.2.1 ∈ X then 1 else 0) := by
        simp only [pairCharge, x₀, x₁, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const_zero]
      rw [hq_sum, if_pos hx0X, ← h1q2, if_neg hyX]; omega
  have hsumB : ∑ q ∈ cB, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤ 8 * e3 * 400000 := by
    refine hsum_single_case cB x₁ x₀ fun q hq => ?_
    simp only [cB, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ⟨_, h0in, _⟩
    rcases h0in with h0q1 | h0q2
    · refine ⟨q.val.2.1, Or.inl ⟨h0q1.symm, rfl⟩, fun X hyX hx1X => ?_⟩
      have hq_sum : ∑ z ∈ X, pairCharge p q z =
          (if x₀ ∈ X then (1 : ℤ) else 0) + (if x₁ ∈ X then 1 else 0) -
          (if q.val.1.1 ∈ X then 1 else 0) - (if q.val.2.1 ∈ X then 1 else 0) := by
        simp only [pairCharge, x₀, x₁, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const_zero]
      rw [hq_sum, if_pos hx1X, ← h0q1, if_neg hyX]; omega
    · refine ⟨q.val.1.1, Or.inr ⟨h0q2.symm, rfl⟩, fun X hyX hx1X => ?_⟩
      have hq_sum : ∑ z ∈ X, pairCharge p q z =
          (if x₀ ∈ X then (1 : ℤ) else 0) + (if x₁ ∈ X then 1 else 0) -
          (if q.val.1.1 ∈ X then 1 else 0) - (if q.val.2.1 ∈ X then 1 else 0) := by
        simp only [pairCharge, x₀, x₁, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const_zero]
      rw [hq_sum, if_pos hx1X, ← h0q2, if_neg hyX]; omega
  have hsumC : ∑ q ∈ cC, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤
      4 * e3 * 400000 + 8 * e3 ^ 2 * 400000 * 400000 := by
    let trees0 := (Finset.univ : Finset (Finset (Bond L))).filter (IsTreeExt {x₀})
    let trees1 := (Finset.univ : Finset (Finset (Bond L))).filter (IsTreeExt {x₁})
    let bothIn : ModePair L → Finset (Bond L) → Prop := fun q T =>
      q.val.1.1 ∈ treeVerts x₀ T ∧ q.val.2.1 ∈ treeVerts x₀ T
    let splitInX : ModePair L → Finset (Site L) → Finset (Bond L) → Prop := fun q X T₂ =>
      (q.val.1.1 ∈ X ∧ q.val.2.1 ∈ treeVerts x₁ T₂) ∨ (q.val.1.1 ∈ treeVerts x₁ T₂ ∧ q.val.2.1 ∈ X)
    let splitIn : ModePair L → Finset (Bond L) → Finset (Bond L) → Prop := fun q T₁ T₂ =>
      splitInX q (treeVerts x₀ T₁) T₂
    have hq_bound : ∀ q ∈ cC,
        ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ ≤
          e3 * ∑ T₁ ∈ trees0.filter (bothIn q), α ^ T₁.card +
          e3 ^ 2 * ∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1.filter (splitIn q T₁),
            α ^ T₁.card * α ^ T₂.card := by
      intro q _
      let tailB : Finset (Site L) → ℝ := fun X =>
        e3 * ∑ T₂ ∈ trees1.filter (splitInX q X), α ^ T₂.card
      let g1 : Finset (Site L) → ℝ := fun X =>
        e3 * Real.exp (3 * β * |t| * ((X.card - 1 : ℕ) : ℝ)) * Z *
          ((if q.val.1.1 ∈ X ∧ q.val.2.1 ∈ X then (1 : ℝ) else 0) + tailB X)
      rw [hgam_eq q, div_le_iff₀ hZpos]
      have hexp1 := expand_cluster hL hV hVc hβ (pairOp_charge_shift p q)
        ∅ (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
        (fun b hc => by obtain ⟨u, _, _, _, hu, _⟩ := hc; exact absurd hu (Finset.notMem_empty u))
        (fun _ _ => rfl) x₀ (Finset.notMem_empty x₀)
        (fun X => ∑ z ∈ X, pairCharge p q z = 0)
        (fun _ _ _ hnot => hnot)
        (fun seq => g1 (verts {x₀} seq))
        (fun _ => by positivity)
        (fun seq ins hval _ hst hs hn hcomm s hs_in => by
          set X := verts {x₀} seq
          have hXcard : X.card = seq.length + 1 := by
            dsimp only [X]
            rw [verts_eq_treeVerts hval, treeVerts_card_le hL ⟨seq, hval⟩, hval.length_eq_card]
          have heX : Real.exp (3 * β * |t| * (X.card : ℝ)) =
              e3 * Real.exp (3 * β * |t| * ((X.card - 1 : ℕ) : ℝ)) := by
            rw [hXcard]; push_cast
            rw [show 3 * β * |t| * ((seq.length : ℝ) + 1) =
              3 * β * |t| + 3 * β * |t| * (seq.length : ℝ) by ring, Real.exp_add]
          have hx0X : x₀ ∈ X := verts_subset_verts {x₀} seq (Finset.mem_singleton_self x₀)
          have hq_eq : ∀ Y : Finset (Site L), ∑ z ∈ Y, pairCharge p q z =
              (if x₀ ∈ Y then (1 : ℤ) else 0) + (if x₁ ∈ Y then 1 else 0) -
              (if q.val.1.1 ∈ Y then 1 else 0) - (if q.val.2.1 ∈ Y then 1 else 0) := fun Y => by
            simp only [pairCharge, x₀, x₁, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const_zero]
          have hsome : q.val.1.1 ∈ X ∨ q.val.2.1 ∈ X := by
            by_contra hnone; push Not at hnone
            have := hq_eq X; rw [hst, if_pos hx0X, if_neg hnone.1, if_neg hnone.2] at this
            by_cases hx1X : x₁ ∈ X <;> simp [hx1X] at this
          by_cases hboth : q.val.1.1 ∈ X ∧ q.val.2.1 ∈ X
          · have htr := norm_trace_toAux_le hβ (ham_isHermitian hV t (stoppedW ∅ (fun _ => 1) {x₀} seq s)) (opNormLe_pairOp p q) hs hn
            have hpb := partition_bound hL hV hVc (t := t) hβ X ∅ (Finset.disjoint_empty_right _)
              (stoppedW ∅ (fun _ => 1) {x₀} seq s)
              (stoppedW_range (fun _ => ⟨zero_le_one, le_rfl⟩) {x₀} seq hs_in)
              (fun b hcr => by dsimp only [stoppedW]; rw [if_pos (show crosses (verts {x₀} seq) b from hcr)])
              (fun b hcr => by obtain ⟨u, _, _, _, hu, _⟩ := hcr; exact absurd hu (Finset.notMem_empty u))
              (fun b hd => by
                have hd' : Disjoint (bondEndpoints b) X := by simpa using hd
                have hnc : ¬ crosses X b := by
                  rintro ⟨u, hu, _, _, huX, _⟩; exact Finset.disjoint_left.mp hd' hu huX
                dsimp only [stoppedW]; rw [if_neg (show ¬ crosses (verts {x₀} seq) b from hnc)]
                exact activeW_of_disjoint (fun _ _ => rfl) {x₀} seq s (by rw [Finset.empty_union]; exact hd'))
            simp only [Finset.card_empty, add_zero, heX] at hpb
            calc ‖Matrix.trace (pairOp p q * toAux β _ 0 ins)‖
                ≤ 1 * insNormProd ins * _ := htr
              _ ≤ insNormProd ins * (e3 * Real.exp (3 * β * |t| * ((X.card - 1 : ℕ) : ℝ)) * Z) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hpb (insNormProd_nonneg hn)
              _ ≤ insNormProd ins * g1 X := by
                  refine mul_le_mul_of_nonneg_left ?_ (insNormProd_nonneg hn)
                  simp only [g1, if_pos hboth]
                  have hpref : 0 ≤ e3 * Real.exp (3 * β * |t| * ((X.card - 1 : ℕ) : ℝ)) * Z := by positivity
                  have htb : 0 ≤ tailB X := by positivity
                  linarith [mul_nonneg hpref htb]
          · have hx1_not : x₁ ∉ X := fun hx1X => by
              have := hq_eq X; rw [hst, if_pos hx0X, if_pos hx1X] at this
              rcases hsome with h1 | h2
              · rw [if_pos h1, if_neg (fun h => hboth ⟨h1, h⟩)] at this; omega
              · rw [if_neg (fun h => hboth ⟨h, h2⟩), if_pos h2] at this; omega
            obtain ⟨y₂, hy₂_split, hstop2⟩ : ∃ y₂,
                (∀ T₂ : Finset (Bond L), y₂ ∈ treeVerts x₁ T₂ → splitInX q X T₂) ∧
                (∀ Y : Finset (Site L), Disjoint Y X → x₁ ∈ Y → y₂ ∉ Y → ∑ z ∈ Y, pairCharge p q z ≠ 0) := by
              rcases hsome with h1 | h2
              · refine ⟨q.val.2.1, fun T₂ h2 => Or.inl ⟨h1, h2⟩, fun Y hYX hx1Y hy2Y => ?_⟩
                rw [hq_eq Y, if_neg (fun h => Finset.disjoint_left.mp hYX h hx0X),
                  if_pos hx1Y, if_neg (fun h => Finset.disjoint_left.mp hYX h h1), if_neg hy2Y]; omega
              · refine ⟨q.val.1.1, fun T₂ h1 => Or.inr ⟨h1, h2⟩, fun Y hYX hx1Y hy2Y => ?_⟩
                rw [hq_eq Y, if_neg (fun h => Finset.disjoint_left.mp hYX h hx0X),
                  if_pos hx1Y, if_neg hy2Y, if_neg (fun h => Finset.disjoint_left.mp hYX h h2)]; omega
            let baseW2 := stoppedW ∅ (fun _ => 1) {x₀} seq s
            have hexp2 := expand_cluster hL hV hVc hβ (pairOp_charge_shift p q)
              X baseW2
              (stoppedW_range (fun _ => ⟨zero_le_one, le_rfl⟩) {x₀} seq hs_in)
              (fun b hcr => by dsimp only [baseW2, stoppedW]; rw [if_pos (show crosses (verts {x₀} seq) b from hcr)])
              (fun b hd => by
                have hnc : ¬ crosses (verts {x₀} seq) b := by
                  rintro ⟨u, hu, _, _, huX, _⟩; exact Finset.disjoint_left.mp hd hu huX
                dsimp only [baseW2, stoppedW]; rw [if_neg hnc]
                exact activeW_of_disjoint (fun _ _ => rfl) {x₀} seq s (by rw [Finset.empty_union]; exact hd))
              x₁ hx1_not (fun Y => y₂ ∈ Y)
              (fun Y hYX hx1Y hnot => hstop2 Y hYX hx1Y hnot)
              (fun seq2 => Real.exp (3 * β * |t| * (X.card : ℝ)) *
                e3 * Real.exp (3 * β * |t| * (seq2.length : ℝ)) * Z)
              (fun _ => by positivity)
              (fun seq2 ins2 hval2 hdisj2 _ hs2 hn2 _ s2 hs2_in => by
                have htr2 := norm_trace_toAux_le hβ (ham_isHermitian hV t (stoppedW X baseW2 {x₁} seq2 s2)) (opNormLe_pairOp p q) hs2 hn2
                have hpb2 := partition_bound hL hV hVc (t := t) hβ X (verts {x₁} seq2) hdisj2.symm
                  (stoppedW X baseW2 {x₁} seq2 s2)
                  (stoppedW_range (stoppedW_range (fun _ => ⟨zero_le_one, le_rfl⟩) {x₀} seq hs_in) {x₁} seq2 hs2_in)
                  (fun b hcr => by
                    dsimp only [stoppedW]
                    by_cases h1 : crosses (verts {x₁} seq2) b
                    · rw [if_pos h1]
                    · rw [if_neg h1]
                      dsimp only [activeW, baseW2, stoppedW]
                      rw [if_pos (show crosses (verts {x₀} seq) b from hcr)]
                      exact zero_mul _)
                  (fun b hcr => by dsimp only [stoppedW]; rw [if_pos hcr])
                  (fun b hd => by
                    have hnc : ¬ crosses (verts {x₁} seq2) b := by
                      rintro ⟨u, hu, _, _, huY, _⟩
                      exact Finset.disjoint_left.mp hd hu (Finset.mem_union_right _ huY)
                    simp only [stoppedW, if_neg hnc]
                    exact activeW_of_disjoint (fun b' hb' => by
                      have hncX : ¬ crosses (verts {x₀} seq) b' := by
                        rintro ⟨u, hu, _, _, huX, _⟩; exact Finset.disjoint_left.mp hb' hu huX
                      dsimp only [baseW2, stoppedW]; rw [if_neg hncX]
                      exact activeW_of_disjoint (fun _ _ => rfl) {x₀} seq s (by rw [Finset.empty_union]; exact hb'))
                      {x₁} seq2 s2 hd)
                have hYcard : (verts {x₁} seq2).card = seq2.length + 1 := by
                  rw [verts_eq_treeVerts hval2, treeVerts_card_le hL ⟨seq2, hval2⟩, hval2.length_eq_card]
                have heXY : Real.exp (3 * β * |t| * ((X.card + (verts {x₁} seq2).card : ℕ) : ℝ)) =
                    Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                      Real.exp (3 * β * |t| * (seq2.length : ℝ)) := by
                  rw [hYcard]; push_cast
                  rw [show 3 * β * |t| * ((X.card : ℝ) + ((seq2.length : ℝ) + 1)) =
                    3 * β * |t| * (X.card : ℝ) + 3 * β * |t| +
                    3 * β * |t| * (seq2.length : ℝ) by ring, Real.exp_add, Real.exp_add]
                rw [heXY] at hpb2
                calc ‖Matrix.trace (pairOp p q * toAux β _ 0 ins2)‖
                    ≤ 1 * insNormProd ins2 * _ := htr2
                  _ ≤ insNormProd ins2 * (Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                        Real.exp (3 * β * |t| * (seq2.length : ℝ)) * Z) := by
                      rw [one_mul]; exact mul_le_mul_of_nonneg_left hpb2 (insNormProd_nonneg hn2))
              (Fintype.card (Site L)) [] ins
              (Finset.card_le_univ _) (by simp [IsValidOrder])
              (by simpa [verts] using Finset.disjoint_singleton_left.mpr hx1_not)
              hs hn
              (fun r hr Y hYX _ => hcomm r hr Y (by simpa using hYX))
            have hact2_nil : activeW X baseW2 {x₁} [] Fin.elim0 = baseW2 := by ext b; simp [activeW]
            simp only [List.length_nil, iterInt, seqMono, Finset.univ_eq_empty, Finset.prod_empty,
              one_mul, hact2_nil] at hexp2
            have hts2 := stopSum_nil_le_treeSum hL X x₁ (fun Y => y₂ ∈ Y) (by positivity : 0 ≤ 2 * β * |t|)
              (fun Y => Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                Real.exp (3 * β * |t| * ((Y.card - 1 : ℕ) : ℝ)) * Z)
              (fun _ => by positivity)
              (fun T => Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                Real.exp (3 * β * |t| * (T.card : ℝ)) * Z)
              (fun T hT => by rw [treeVerts_card_le hL hT]; simp)
            have hmatch2 : stopSum X x₁ (fun Y => y₂ ∈ Y) (2 * β * |t|)
                (fun seq2 => Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                  Real.exp (3 * β * |t| * (seq2.length : ℝ)) * Z) [] =
              stopSum X x₁ (fun Y => y₂ ∈ Y) (2 * β * |t|)
                (fun seq2 => Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                  Real.exp (3 * β * |t| * (((verts {x₁} seq2).card - 1 : ℕ) : ℝ)) * Z) [] := by
              refine Finset.sum_congr rfl fun r hr => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsStopExt] at hr
              have hc := hr.2.1.verts_card hL
              rw [hr.2.1.toFinset_eq, ← hr.2.1.length_eq_card, Finset.card_singleton] at hc
              dsimp only; rw [hc]; simp
            have hsub_t2 : (Finset.univ : Finset (Finset (Bond L))).filter
                (fun T => IsTreeExt {x₁} T ∧ y₂ ∈ treeVerts x₁ T) ⊆ trees1.filter (splitInX q X) := by
              intro T hT; simp only [trees1, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
              exact ⟨hT.1, hy₂_split T hT.2⟩
            have hsum2_le : stopSum X x₁ (fun Y => y₂ ∈ Y) (2 * β * |t|)
                (fun seq2 => Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                  Real.exp (3 * β * |t| * (seq2.length : ℝ)) * Z) [] ≤ g1 X := by
              calc _ = _ := hmatch2
                _ ≤ ∑ T₂ ∈ (Finset.univ : Finset (Finset (Bond L))).filter
                      (fun T => IsTreeExt {x₁} T ∧ y₂ ∈ treeVerts x₁ T),
                      (2 * β * |t|) ^ T₂.card * (Real.exp (3 * β * |t| * (X.card : ℝ)) * e3 *
                        Real.exp (3 * β * |t| * (T₂.card : ℝ)) * Z) := by convert hts2
                _ = Real.exp (3 * β * |t| * (X.card : ℝ)) * Z *
                      (e3 * ∑ T₂ ∈ (Finset.univ : Finset (Finset (Bond L))).filter
                        (fun T => IsTreeExt {x₁} T ∧ y₂ ∈ treeVerts x₁ T), α ^ T₂.card) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun T₂ _ => ?_
                    have hpow : α ^ T₂.card = (2 * β * |t|) ^ T₂.card *
                        Real.exp (3 * β * |t| * (T₂.card : ℝ)) := by
                      simp only [α, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
                    rw [hpow]; ring
                _ ≤ Real.exp (3 * β * |t| * (X.card : ℝ)) * Z * tailB X :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg hsub_t2 fun _ _ _ => pow_nonneg hα0 _)
                        he3_pos.le)
                      (by positivity)
                _ ≤ g1 X := by
                    rw [heX]; simp only [g1, if_neg hboth, zero_add]; exact le_rfl
            exact le_trans hexp2 (mul_le_mul_of_nonneg_left hsum2_le (insNormProd_nonneg hn)))
        (Fintype.card (Site L)) [] []
        (Finset.card_le_univ _) (by simp [IsValidOrder]) (Finset.disjoint_empty_right _)
        (by simp [InsSorted]) (fun _ h => by cases h) (fun _ h => by cases h)
      have hact_nil : activeW ∅ (fun _ => 1) {x₀} [] Fin.elim0 = fun _ => 1 := by ext b; simp [activeW]
      simp only [List.length_nil, iterInt, seqMono, Finset.univ_eq_empty, Finset.prod_empty,
        one_mul, insNormProd, List.map_nil, List.prod_nil, hact_nil] at hexp1
      have hts1 := stopSum_nil_le_treeSum hL ∅ x₀ (fun X => ∑ z ∈ X, pairCharge p q z = 0)
        (by positivity : 0 ≤ 2 * β * |t|) g1 (fun _ => by positivity)
        (fun T₁ => e3 * Real.exp (3 * β * |t| * (T₁.card : ℝ)) * Z *
          ((if bothIn q T₁ then (1 : ℝ) else 0) + tailB (treeVerts x₀ T₁)))
        (fun T₁ hT₁ => by simp only [g1, bothIn, treeVerts_card_le hL hT₁]; simp)
      have hsub0 : (Finset.univ : Finset (Finset (Bond L))).filter
          (fun T => IsTreeExt {x₀} T ∧ ∑ z ∈ treeVerts x₀ T, pairCharge p q z = 0) ⊆ trees0 :=
        fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.1⟩
      calc ‖Matrix.trace (pairOp p q * toAux β H 0 [])‖
          ≤ _ := le_trans hexp1 hts1
        _ ≤ ∑ T₁ ∈ trees0, (2 * β * |t|) ^ T₁.card *
              (e3 * Real.exp (3 * β * |t| * (T₁.card : ℝ)) * Z *
                ((if bothIn q T₁ then (1 : ℝ) else 0) + tailB (treeVerts x₀ T₁))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => hsub0 (by convert hT)) fun _ _ _ => by positivity
        _ = (e3 * ∑ T₁ ∈ trees0.filter (bothIn q), α ^ T₁.card +
             e3 ^ 2 * ∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1.filter (splitIn q T₁),
               α ^ T₁.card * α ^ T₂.card) * Z := by
            have hpow : ∀ T₁ : Finset (Bond L), α ^ T₁.card = (2 * β * |t|) ^ T₁.card *
                Real.exp (3 * β * |t| * (T₁.card : ℝ)) := fun T₁ => by
              simp only [α, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
            calc _ = ∑ T₁ ∈ trees0, (e3 * (if bothIn q T₁ then α ^ T₁.card else 0) +
                      e3 * (α ^ T₁.card * tailB (treeVerts x₀ T₁))) * Z := by
                    refine Finset.sum_congr rfl fun T₁ _ => ?_
                    rw [hpow T₁]; split_ifs <;> ring
              _ = (e3 * ∑ T₁ ∈ trees0, (if bothIn q T₁ then α ^ T₁.card else 0) +
                   e3 * ∑ T₁ ∈ trees0, α ^ T₁.card * tailB (treeVerts x₀ T₁)) * Z := by
                    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ = _ := by
                    rw [← Finset.sum_filter]
                    congr 1; congr 1
                    simp only [tailB, splitIn, sq, mul_assoc, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun T₁ _ =>
                      Finset.sum_congr rfl fun T₂ _ => by ring
    calc ∑ q ∈ cC, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖
        ≤ ∑ q ∈ cC, (e3 * ∑ T₁ ∈ trees0.filter (bothIn q), α ^ T₁.card +
            e3 ^ 2 * ∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1.filter (splitIn q T₁),
              α ^ T₁.card * α ^ T₂.card) :=
          Finset.sum_le_sum hq_bound
      _ = e3 * ∑ T₁ ∈ trees0, α ^ T₁.card * ((cC.filter fun q => bothIn q T₁).card : ℝ) +
          e3 ^ 2 * ∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1, α ^ T₁.card * α ^ T₂.card *
            ((cC.filter fun q => splitIn q T₁ T₂).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          · congr 1; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T₁ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          · congr 1
            have hswap : ∑ q ∈ cC, ∑ T₁ ∈ trees0,
                  ∑ T₂ ∈ trees1.filter (splitIn q T₁), α ^ T₁.card * α ^ T₂.card =
                ∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1, ∑ q ∈ cC,
                  if splitIn q T₁ T₂ then α ^ T₁.card * α ^ T₂.card else 0 := by
              calc _ = ∑ q ∈ cC, ∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1,
                      if splitIn q T₁ T₂ then α ^ T₁.card * α ^ T₂.card else 0 := by
                    refine Finset.sum_congr rfl fun q _ =>
                      Finset.sum_congr rfl fun T₁ _ => Finset.sum_filter _ _
                _ = ∑ T₁ ∈ trees0, ∑ q ∈ cC, ∑ T₂ ∈ trees1,
                      if splitIn q T₁ T₂ then α ^ T₁.card * α ^ T₂.card else 0 := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ e3 * ∑ T₁ ∈ trees0, 4 * (((T₁.card + 1 : ℕ) : ℝ) ^ 2 * α ^ T₁.card) +
          e3 ^ 2 * ∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1,
            8 * (((T₁.card + 1 : ℕ) : ℝ) * α ^ T₁.card) *
              (((T₂.card + 1 : ℕ) : ℝ) * α ^ T₂.card) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T₁ hT₁ => ?_) he3_pos.le
            have htree := (Finset.mem_filter.mp hT₁).2
            have hsub : cC.filter (fun q => bothIn q T₁) ⊆
                (Finset.univ : Finset (ModePair L)).filter
                  fun q => q.val.1.1 ∈ treeVerts x₀ T₁ ∧ q.val.2.1 ∈ treeVerts x₀ T₁ :=
              fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
            have hc := card_pairs_in_set (treeVerts x₀ T₁)
            rw [treeVerts_card_le hL htree] at hc
            have hle : ((cC.filter fun q => bothIn q T₁).card : ℝ) ≤
                4 * ((T₁.card + 1 : ℕ) : ℝ) ^ 2 := by
              have : (cC.filter fun q => bothIn q T₁).card ≤ 4 * (T₁.card + 1) ^ 2 := by
                have := le_trans (Finset.card_le_card hsub) hc; nlinarith
              exact_mod_cast this
            nlinarith [pow_nonneg hα0 T₁.card]
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T₁ hT₁ =>
              Finset.sum_le_sum fun T₂ hT₂ => ?_) (sq_nonneg _)
            have ht1 := (Finset.mem_filter.mp hT₁).2
            have ht2 := (Finset.mem_filter.mp hT₂).2
            have hsub : cC.filter (fun q => splitIn q T₁ T₂) ⊆
                (Finset.univ : Finset (ModePair L)).filter fun q =>
                  (q.val.1.1 ∈ treeVerts x₀ T₁ ∧ q.val.2.1 ∈ treeVerts x₁ T₂) ∨
                  (q.val.1.1 ∈ treeVerts x₁ T₂ ∧ q.val.2.1 ∈ treeVerts x₀ T₁) :=
              fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
            have hc := card_pairs_in_sets (treeVerts x₀ T₁) (treeVerts x₁ T₂)
            rw [treeVerts_card_le hL ht1, treeVerts_card_le hL ht2] at hc
            have hle : ((cC.filter fun q => splitIn q T₁ T₂).card : ℝ) ≤
                8 * ((T₁.card + 1 : ℕ) : ℝ) * ((T₂.card + 1 : ℕ) : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hsub) hc
            nlinarith [mul_nonneg (pow_nonneg hα0 T₁.card) (pow_nonneg hα0 T₂.card)]
      _ = 4 * e3 * ∑ T₁ ∈ trees0, ((T₁.card + 1 : ℕ) : ℝ) ^ 2 * α ^ T₁.card +
          8 * e3 ^ 2 * (∑ T₁ ∈ trees0, ((T₁.card + 1 : ℕ) : ℝ) * α ^ T₁.card) *
            (∑ T₂ ∈ trees1, ((T₂.card + 1 : ℕ) : ℝ) * α ^ T₂.card) := by
          congr 1
          · rw [← Finset.mul_sum]; ring
          · rw [show (∑ T₁ ∈ trees0, ∑ T₂ ∈ trees1,
                8 * (((T₁.card + 1 : ℕ) : ℝ) * α ^ T₁.card) *
                  (((T₂.card + 1 : ℕ) : ℝ) * α ^ T₂.card)) =
              8 * (∑ T₁ ∈ trees0, ((T₁.card + 1 : ℕ) : ℝ) * α ^ T₁.card) *
                (∑ T₂ ∈ trees1, ((T₂.card + 1 : ℕ) : ℝ) * α ^ T₂.card) by
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun T₁ _ => by
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun T₂ _ => by ring]; ring
      _ ≤ 4 * e3 * 400000 + 8 * e3 ^ 2 * 400000 * 400000 := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (le_trans (le_of_eq (Finset.sum_congr (by ext T; simp only [trees0, Finset.mem_filter, Finset.mem_univ, true_and]) (fun _ _ => rfl)))
                (sum_treeExt_sq_le hL x₀ hα0 hα1)) (by positivity)) ?_
          have h1 : ∑ T ∈ trees0, ((T.card + 1 : ℕ) : ℝ) * α ^ T.card ≤ 400000 :=
            le_trans (le_of_eq (Finset.sum_congr (by ext T; simp only [trees0, Finset.mem_filter, Finset.mem_univ, true_and]) (fun _ _ => rfl)))
              (sum_treeExt_lin_le hL x₀ hα0 hα1)
          have h2 : ∑ T ∈ trees1, ((T.card + 1 : ℕ) : ℝ) * α ^ T.card ≤ 400000 :=
            le_trans (le_of_eq (Finset.sum_congr (by ext T; simp only [trees1, Finset.mem_filter, Finset.mem_univ, true_and]) (fun _ _ => rfl)))
              (sum_treeExt_lin_le hL x₁ hα0 hα1)
          have h2n : 0 ≤ ∑ T ∈ trees1, ((T.card + 1 : ℕ) : ℝ) * α ^ T.card :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h12 : (∑ T ∈ trees0, ((T.card + 1 : ℕ) : ℝ) * α ^ T.card) *
              (∑ T ∈ trees1, ((T.card + 1 : ℕ) : ℝ) * α ^ T.card) ≤ 400000 * 400000 :=
            mul_le_mul h1 h2 h2n (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 8 * e3 ^ 2 by positivity)
          linarith
  calc ∑ q : ModePair L, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖
      ≤ ∑ q ∈ cD ∪ cA ∪ cB ∪ cC, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => norm_nonneg _
    _ ≤ ∑ q ∈ cD, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ +
        ∑ q ∈ cA, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ +
        ∑ q ∈ cB, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ +
        ∑ q ∈ cC, ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖ := by
        let f : ModePair L → ℝ := fun q => ‖Matrix.trace (pairOp p q * W) / (Z : ℂ)‖
        have hsu : ∀ s₁ s₂ : Finset (ModePair L), ∑ q ∈ s₁ ∪ s₂, f q ≤ ∑ q ∈ s₁, f q + ∑ q ∈ s₂, f q := by
          intro s₁ s₂
          have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
          have hnn : 0 ≤ ∑ q ∈ s₁ ∩ s₂, f q := Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
        have h1 := hsu (cD ∪ cA ∪ cB) cC
        have h2 := hsu (cD ∪ cA) cB
        have h3 := hsu cD cA
        linarith
    _ ≤ 16 + 8 * e3 * 400000 + 8 * e3 * 400000 +
          (4 * e3 * 400000 + 8 * e3 ^ 2 * 400000 * 400000) := by linarith
    _ ≤ (10 : ℝ) ^ 13 := by nlinarith [he3_pos, he3_le]

end MainProof

end PC476Proof

open PC476 in
/-- An interaction-uniform Yang pair bound at the proposed cubic-lattice cutoff. -/
theorem cubicCanonicalYangPairBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ (m : ℕ), m ≤ L ^ 3 →
      ∀ (t β : ℝ), 0 < β → β * |t| ≤ (1 : ℝ) / 28 →
      ∀ (V : Matrix (Sector L (2 * m)) (Sector L (2 * m)) ℂ),
        V.IsHermitian → ConservesSiteCharge V →
      ∀ (u : ModePair L → ℂ),
        pairExpectation β (restrictToSector (kinetic t) + V) u ≤
          C * ∑ p : ModePair L, Complex.normSq (u p) := by
  refine ⟨(10 : ℝ) ^ 13, by norm_num, fun L _ hL m hm t β hβ hβt V hV hVc u => ?_⟩
  haveI : Nonempty (Sector L (2 * m)) := PC476Proof.sector_nonempty L m hm
  set H := PC476Proof.ham V t (fun _ => 1)
  have hH_eq : restrictToSector (kinetic t) + V = H := (PC476Proof.ham_ones_eq t).symm
  rw [hH_eq]
  set W := gibbsWeight β H
  have hβH : (β • H).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, show star β = β from rfl, (PC476Proof.ham_isHermitian hV t _).eq]
  have hW_eq : W = NormedSpace.exp (-(β • H)) := by
    simp [W, gibbsWeight, neg_smul]
  have hW_herm : W.IsHermitian := by
    unfold W gibbsWeight
    exact PC476Proof.exp_real_smul_isHermitian (PC476Proof.ham_isHermitian hV t _) (-β)
  set Z := (Matrix.trace W).re
  have hZpos : 0 < Z := by
    change 0 < (Matrix.trace W).re; rw [hW_eq]
    exact PC476Proof.trace_exp_neg_pos hβH
  have hZ_eq : Matrix.trace W = (Z : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, hW_eq]; exact PC476Proof.trace_exp_neg_im hβH
  let Γ : ModePair L → ModePair L → ℂ := fun p q => Matrix.trace (PC476Proof.pairOp p q * W) / (Z : ℂ)
  have hΓ_sym : ∀ p q, ‖Γ q p‖ = ‖Γ p q‖ := fun p q => by
    have hconj : star (Matrix.trace (PC476Proof.pairOp p q * W)) =
        Matrix.trace (PC476Proof.pairOp q p * W) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hW_herm.eq,
        PC476Proof.pairOp_conjTranspose, Matrix.trace_mul_comm]
    simp only [Γ, norm_div]
    rw [← hconj, norm_star]
  have hexp : pairExpectation β H u = (∑ p : ModePair L, ∑ q : ModePair L, star (u p) * u q * Γ p q).re := by
    unfold pairExpectation
    change (Matrix.trace (restrictToSector ((pairAnnihilator u)ᴴ * pairAnnihilator u) * W) /
      Matrix.trace W).re = _
    rw [hZ_eq]
    have hBB : (pairAnnihilator u)ᴴ * pairAnnihilator u =
        ∑ p : ModePair L, ∑ q : ModePair L, (star (u p) * u q) • PC476Proof.pairFullOp p q := by
      unfold pairAnnihilator PC476Proof.pairFullOp
      rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm, Complex.star_def]
    rw [hBB, PC476Proof.restrictToSector_sum, Finset.sum_mul, Matrix.trace_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PC476Proof.restrictToSector_sum, Finset.sum_mul, Matrix.trace_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsm : restrictToSector (N := 2 * m) ((star (u p) * u q) • PC476Proof.pairFullOp p q) =
        (star (u p) * u q) • PC476Proof.pairOp p q := by
      ext s t; simp [restrictToSector, PC476Proof.pairOp]
    rw [hsm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  rw [hexp]
  calc (∑ p : ModePair L, ∑ q : ModePair L, star (u p) * u q * Γ p q).re
      ≤ ‖∑ p : ModePair L, ∑ q : ModePair L, star (u p) * u q * Γ p q‖ := Complex.re_le_norm _
    _ ≤ ∑ p : ModePair L, ∑ q : ModePair L, ‖star (u p) * u q * Γ p q‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ p : ModePair L, ∑ q : ModePair L,
          ‖Γ p q‖ * ((Complex.normSq (u p) + Complex.normSq (u q)) / 2) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul, norm_mul, norm_star, mul_comm (‖u p‖ * ‖u q‖)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        nlinarith [sq_nonneg (‖u p‖ - ‖u q‖)]
    _ = ∑ p : ModePair L, Complex.normSq (u p) * ∑ q : ModePair L, ‖Γ p q‖ := by
        have h1 : (∑ p : ModePair L, ∑ q : ModePair L,
              ‖Γ p q‖ * ((Complex.normSq (u p) + Complex.normSq (u q)) / 2)) =
            (1 / 2 : ℝ) * (∑ p, Complex.normSq (u p) * ∑ q, ‖Γ p q‖) +
            (1 / 2 : ℝ) * (∑ q, Complex.normSq (u q) * ∑ p, ‖Γ p q‖) := by
          have hL : (∑ p : ModePair L, ∑ q : ModePair L,
                ‖Γ p q‖ * ((Complex.normSq (u p) + Complex.normSq (u q)) / 2)) =
              (∑ p : ModePair L, ∑ q : ModePair L, (1 / 2 : ℝ) * (Complex.normSq (u p) * ‖Γ p q‖)) +
              (∑ p : ModePair L, ∑ q : ModePair L, (1 / 2 : ℝ) * (Complex.normSq (u q) * ‖Γ p q‖)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => by ring
          rw [hL]; congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum, Finset.mul_sum]
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum, Finset.mul_sum]
        rw [h1]
        have h2 : (∑ q : ModePair L, Complex.normSq (u q) * ∑ p : ModePair L, ‖Γ p q‖) =
            ∑ p : ModePair L, Complex.normSq (u p) * ∑ q : ModePair L, ‖Γ p q‖ :=
          Finset.sum_congr rfl fun p _ =>
            congrArg (Complex.normSq (u p) * ·) (Finset.sum_congr rfl fun q _ => hΓ_sym p q)
        rw [h2]; ring
    _ ≤ ∑ p : ModePair L, Complex.normSq (u p) * (10 : ℝ) ^ 13 :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (PC476Proof.row_sum_pair_bound L hL m hm t β hβ hβt V hV hVc p)
          (Complex.normSq_nonneg _)
    _ = (10 : ℝ) ^ 13 * ∑ p : ModePair L, Complex.normSq (u p) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
