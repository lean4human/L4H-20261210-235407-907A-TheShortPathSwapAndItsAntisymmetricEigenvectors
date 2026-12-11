import Target

open Finset
open scoped Classical

private abbrev vLeft (r : ℕ) : ThetaVertex (thetaLengths 3 3 r) := .inl 0
private abbrev vRight (r : ℕ) : ThetaVertex (thetaLengths 3 3 r) := .inl 1
private abbrev theta (r : ℕ) := thetaGraph (thetaLengths 3 3 r)

private theorem neighbor00 (r : ℕ) :
    (theta r).neighborFinset (shortVertex r 0 0) = {vLeft r, shortVertex r 0 1} := by
  classical
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with t | ⟨i, j⟩
  · fin_cases t <;> simp [theta, thetaGraph, shortVertex, vLeft, SimpleGraph.fromRel]
  · fin_cases i
    · fin_cases j <;> simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel] <;> (intro h; have hi := congrArg (fun x => (x.1 : ℕ)) h; have hj := congrArg (fun x => (x.2 : ℕ)) h; norm_num at *)
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi

private theorem neighbor01 (r : ℕ) :
    (theta r).neighborFinset (shortVertex r 0 1) = {vRight r, shortVertex r 0 0} := by
  classical
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with t | ⟨i, j⟩
  · fin_cases t <;> simp [theta, thetaGraph, shortVertex, vRight, SimpleGraph.fromRel]
  · fin_cases i
    · fin_cases j <;> simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel] <;> (intro h; have hi := congrArg (fun x => (x.1 : ℕ)) h; have hj := congrArg (fun x => (x.2 : ℕ)) h; norm_num at *)
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi

private theorem neighbor10 (r : ℕ) :
    (theta r).neighborFinset (shortVertex r 1 0) = {vLeft r, shortVertex r 1 1} := by
  classical
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with t | ⟨i, j⟩
  · fin_cases t <;> simp [theta, thetaGraph, shortVertex, vLeft, SimpleGraph.fromRel]
  · fin_cases i
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi
    · fin_cases j <;> simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel] <;> (intro h; have hi := congrArg (fun x => (x.1 : ℕ)) h; have hj := congrArg (fun x => (x.2 : ℕ)) h; norm_num at *)
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi

private theorem neighbor11 (r : ℕ) :
    (theta r).neighborFinset (shortVertex r 1 1) = {vRight r, shortVertex r 1 0} := by
  classical
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with t | ⟨i, j⟩
  · fin_cases t <;> simp [theta, thetaGraph, shortVertex, vRight, SimpleGraph.fromRel]
  · fin_cases i
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi
    · fin_cases j <;> simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel] <;> (intro h; have hi := congrArg (fun x => (x.1 : ℕ)) h; have hj := congrArg (fun x => (x.2 : ℕ)) h; norm_num at *)
    · simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
      intro h
      have hi := congrArg (fun x => (x.1 : ℕ)) h
      norm_num at hi

private theorem spectralAt (r : ℕ) (e : ℝ) (f : ThetaVertex (thetaLengths 3 3 r) → ℝ)
    (v : ThetaVertex (thetaLengths 3 3 r)) :
    (spectralMatrix (theta r) e).mulVec f v =
      (theta r).degree v * f v - e * ∑ u ∈ (theta r).neighborFinset v, f u := by
  simp only [spectralMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, SimpleGraph.degMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply]

private theorem thetaEquitable (r : ℕ) (e : ℝ)
    (f : ThetaVertex (thetaLengths 3 3 r) → ℝ) (hf : agreesOnCells r f) :
    agreesOnCells r ((spectralMatrix (theta r) e).mulVec f) := by
  have h0 := hf 0
  have h1 := hf 1
  simp [shortVertex] at h0 h1
  intro j
  simp only [spectralAt, SimpleGraph.degree]
  fin_cases j
  · change ((theta r).neighborFinset (shortVertex r 0 0)).card * f (shortVertex r 0 0) -
        e * ∑ u ∈ (theta r).neighborFinset (shortVertex r 0 0), f u =
      ((theta r).neighborFinset (shortVertex r 1 0)).card * f (shortVertex r 1 0) -
        e * ∑ u ∈ (theta r).neighborFinset (shortVertex r 1 0), f u
    rw [neighbor00, neighbor10]
    simp [vLeft, shortVertex, h0, h1]
  · change ((theta r).neighborFinset (shortVertex r 0 1)).card * f (shortVertex r 0 1) -
        e * ∑ u ∈ (theta r).neighborFinset (shortVertex r 0 1), f u =
      ((theta r).neighborFinset (shortVertex r 1 1)).card * f (shortVertex r 1 1) -
        e * ∑ u ∈ (theta r).neighborFinset (shortVertex r 1 1), f u
    rw [neighbor01, neighbor11]
    simp [vRight, shortVertex, h0, h1]

private def shortCode (r : ℕ) : ThetaVertex (thetaLengths 3 3 r) → ℕ × ℕ
  | .inl t => (3, t.val)
  | .inr ⟨i, j⟩ => (i.val, j.val)

private theorem shortCode_apply (r : ℕ) (i j : Fin 2) :
    shortCode r (shortVertex r i j) = (i.val, j.val) := by
  fin_cases i <;> rfl

private theorem short_eq (r : ℕ) (i j k l : Fin 2) :
    shortVertex r i j = shortVertex r k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have hc := congrArg (shortCode r) h
    rw [shortCode_apply, shortCode_apply, Prod.mk.injEq] at hc
    exact ⟨Fin.ext hc.1, Fin.ext hc.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem shortExpansion (r : ℕ) (B C : ℝ) :
    antisymmetricVector r B C =
      Pi.single (shortVertex r 0 0) B + Pi.single (shortVertex r 0 1) C +
      Pi.single (shortVertex r 1 0) (-B) + Pi.single (shortVertex r 1 1) (-C) := by
  classical
  funext v
  by_cases h0 : v = shortVertex r 0 0
  · subst v
    simp [antisymmetricVector, short_eq]
  by_cases h1 : v = shortVertex r 0 1
  · subst v
    simp [antisymmetricVector, short_eq]
  by_cases h2 : v = shortVertex r 1 0
  · subst v
    simp [antisymmetricVector, short_eq]
  by_cases h3 : v = shortVertex r 1 1
  · subst v
    simp [antisymmetricVector, short_eq]
  simp [antisymmetricVector, h0, h1, h2, h3]

private theorem pairTest (r : ℕ) (j : Fin 2) :
    agreesOnCells r (Pi.single (shortVertex r 0 j) (1 : ℝ) +
      Pi.single (shortVertex r 1 j) (1 : ℝ)) := by
  intro k
  simp [Pi.single_apply, short_eq, eq_comm]

private theorem singletonTest (r : ℕ) (v : ThetaVertex (thetaLengths 3 3 r))
    (hv : ∀ i j, v ≠ shortVertex r i j) :
    agreesOnCells r (Pi.single v (1 : ℝ)) := by
  intro j
  simp [Ne.symm (hv 0 j), Ne.symm (hv 1 j)]

private theorem thetaOrthogonal (r : ℕ) (f : ThetaVertex (thetaLengths 3 3 r) → ℝ) :
    (∀ g, agreesOnCells r g → dotProduct f g = 0) ↔
    ∃! bc : ℝ × ℝ, f = antisymmetricVector r bc.1 bc.2 := by
  constructor
  · intro h
    have hpair (j : Fin 2) : f (shortVertex r 1 j) = -f (shortVertex r 0 j) := by
      have hj := h _ (pairTest r j)
      rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one] at hj
      linarith
    have hother (v : ThetaVertex (thetaLengths 3 3 r))
        (hv : ∀ i j, v ≠ shortVertex r i j) : f v = 0 := by
      simpa [dotProduct_single] using h _ (singletonTest r v hv)
    refine ⟨(f (shortVertex r 0 0), f (shortVertex r 0 1)), ?_, ?_⟩
    · funext v
      by_cases h0 : v = shortVertex r 0 0
      · subst v
        simp [antisymmetricVector, short_eq]
      by_cases h1 : v = shortVertex r 0 1
      · subst v
        simp [antisymmetricVector, short_eq]
      by_cases h2 : v = shortVertex r 1 0
      · subst v
        simpa [antisymmetricVector, short_eq] using hpair 0
      by_cases h3 : v = shortVertex r 1 1
      · subst v
        simpa [antisymmetricVector, short_eq] using hpair 1
      have hv : ∀ i j, v ≠ shortVertex r i j := by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals first | exact h0 | exact h1 | exact h2 | exact h3
      simpa [antisymmetricVector, h0, h1, h2, h3] using hother v hv
    · intro b hb
      apply Prod.ext
      · simpa [antisymmetricVector, short_eq] using (congrFun hb (shortVertex r 0 0)).symm
      · simpa [antisymmetricVector, short_eq] using (congrFun hb (shortVertex r 0 1)).symm
  · rintro ⟨⟨B, C⟩, rfl, _⟩ g hg
    have hg0 := hg 0
    have hg1 := hg 1
    rw [shortExpansion, add_dotProduct, add_dotProduct, add_dotProduct,
      single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct, ← hg0, ← hg1]
    ring

private theorem shortAdjOutside (r : ℕ) (v : ThetaVertex (thetaLengths 3 3 r))
    (hv : ∀ i j, v ≠ shortVertex r i j) (j : Fin 2) :
    (theta r).Adj v (shortVertex r 0 j) ↔ (theta r).Adj v (shortVertex r 1 j) := by
  rcases v with t | ⟨i, k⟩
  · fin_cases t <;> fin_cases j <;> simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]
  · fin_cases i
    · fin_cases k
      · exact False.elim (hv 0 0 rfl)
      · exact False.elim (hv 0 1 rfl)
    · fin_cases k
      · exact False.elim (hv 1 0 rfl)
      · exact False.elim (hv 1 1 rfl)
    · fin_cases j <;> simp [theta, thetaGraph, shortVertex, SimpleGraph.fromRel]

private theorem shortMatrixOutside (r : ℕ) (e : ℝ)
    (v : ThetaVertex (thetaLengths 3 3 r)) (hv : ∀ i j, v ≠ shortVertex r i j)
    (j : Fin 2) :
    spectralMatrix (theta r) e v (shortVertex r 0 j) =
      spectralMatrix (theta r) e v (shortVertex r 1 j) := by
  simp only [spectralMatrix, Matrix.sub_apply, Matrix.smul_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, hv 0 j, hv 1 j, ite_false,
    SimpleGraph.adjMatrix_apply, shortAdjOutside r v hv j]

private theorem left_ne_short (r : ℕ) (i j : Fin 2) :
    vLeft r ≠ shortVertex r i j := by
  fin_cases i <;> simp [vLeft, shortVertex]

private theorem right_ne_short (r : ℕ) (i j : Fin 2) :
    vRight r ≠ shortVertex r i j := by
  fin_cases i <;> simp [vRight, shortVertex]

private theorem thetaAction (r : ℕ) (e B C : ℝ) :
    (spectralMatrix (theta r) e).mulVec (antisymmetricVector r B C) =
      antisymmetricVector r (2 * B - e * C) (2 * C - e * B) := by
  funext v
  by_cases h0 : v = shortVertex r 0 0
  · subst v
    rw [spectralAt, SimpleGraph.degree, neighbor00]
    simp [antisymmetricVector, short_eq, left_ne_short]
  by_cases h1 : v = shortVertex r 0 1
  · subst v
    rw [spectralAt, SimpleGraph.degree, neighbor01]
    simp [antisymmetricVector, short_eq, right_ne_short]
  by_cases h2 : v = shortVertex r 1 0
  · subst v
    rw [spectralAt, SimpleGraph.degree, neighbor10]
    simp [antisymmetricVector, short_eq, left_ne_short]
    ring
  by_cases h3 : v = shortVertex r 1 1
  · subst v
    rw [spectralAt, SimpleGraph.degree, neighbor11]
    simp [antisymmetricVector, short_eq, right_ne_short]
    ring
  have hv : ∀ i j, v ≠ shortVertex r i j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact h0 | exact h1 | exact h2 | exact h3
  rw [shortExpansion r B C]
  simp only [Matrix.mulVec, dotProduct_add, dotProduct_single, antisymmetricVector, h0, h1,
    h2, h3, ite_false, ← shortMatrixOutside r e v hv 0, ← shortMatrixOutside r e v hv 1]
  ring

private theorem shortCoordinates (r : ℕ) (x y B C value : ℝ) :
    antisymmetricVector r x y = value • antisymmetricVector r B C ↔
    x = value * B ∧ y = value * C := by
  constructor
  · intro h
    constructor
    · simpa [antisymmetricVector, short_eq, Pi.smul_apply] using
        congrFun h (shortVertex r 0 0)
    · simpa [antisymmetricVector, short_eq, Pi.smul_apply] using
        congrFun h (shortVertex r 0 1)
  · rintro ⟨rfl, rfl⟩
    funext v
    simp only [antisymmetricVector, Pi.smul_apply, smul_eq_mul]
    split <;> try rfl
    split <;> try rfl
    split <;> try ring
    split <;> ring
theorem thetaShortEigenvalues (e : ℝ) (he : e = 1 ∨ e = -1) (value : ℝ) :
    (∃ B C : ℝ, (B ≠ 0 ∨ C ≠ 0) ∧
      2 * B - e * C = value * B ∧ 2 * C - e * B = value * C) ↔
    value = 1 ∨ value = 3 := by
  constructor
  · rintro ⟨B, C, hne, hB, hC⟩
    have sum : (value - (2 - e)) * (B + C) = 0 := by linear_combination -hB - hC
    have dif : (value - (2 + e)) * (B - C) = 0 := by linear_combination -hB + hC
    have root : value = 2 - e ∨ value = 2 + e := by
      by_cases hs : B + C = 0
      · have hd : B - C ≠ 0 := by
          intro hd
          exact hne.elim (fun h => h (by linarith)) (fun h => h (by linarith))
        exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp dif).resolve_right hd))
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp sum).resolve_right hs))
    rcases he with rfl | rfl
    · norm_num at root ⊢; exact root
    · norm_num at root
      exact root.symm
  · rintro (rfl | rfl)
    · rcases he with rfl | rfl
      · exact ⟨1, 1, Or.inl one_ne_zero, by norm_num, by norm_num⟩
      · exact ⟨1, -1, Or.inl one_ne_zero, by norm_num, by norm_num⟩
    · rcases he with rfl | rfl
      · exact ⟨1, -1, Or.inl one_ne_zero, by norm_num, by norm_num⟩
      · exact ⟨1, 1, Or.inl one_ne_zero, by norm_num, by norm_num⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro r _ e he
  refine ⟨thetaEquitable r e, thetaOrthogonal r, thetaAction r e, ?_⟩
  intro value
  simp_rw [thetaAction, shortCoordinates]
  exact thetaShortEigenvalues e he value
