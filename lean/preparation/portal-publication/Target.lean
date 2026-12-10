import Mathlib

-- note.tex, Sections 1 and 4. Two terminals and the interior vertices of three paths.
abbrev ThetaVertex (lengths : Fin 3 → ℕ) :=
  Fin 2 ⊕ (Σ i : Fin 3, Fin (lengths i - 1))

-- note.tex, Section 4. Adjacency consists precisely of the edges along the three paths.
def thetaGraph (lengths : Fin 3 → ℕ) : SimpleGraph (ThetaVertex lengths) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
    | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
    | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val

-- note.tex, Section 4. The three path lengths in order.
abbrev thetaLengths (a b c : ℕ) : Fin 3 → ℕ :=
  ![a, b, c]

-- note.tex, Section 2. The entries a,b and c,d are the interiors of the short paths.
abbrev shortVertex (r : ℕ) (i j : Fin 2) : ThetaVertex (thetaLengths 3 3 r) :=
  if i = 0 then .inr ⟨0, j⟩ else .inr ⟨1, j⟩

-- note.tex, Sections 1 and 3. M_e = D - e A.
noncomputable def spectralMatrix {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : Matrix V V ℝ := by
  classical
  exact G.degMatrix ℝ - e • G.adjMatrix ℝ

-- note.tex, Sections 3 and 11. The symmetric vectors agree on each paired cell.
def agreesOnCells (r : ℕ) (f : ThetaVertex (thetaLengths 3 3 r) → ℝ) : Prop :=
  ∀ j : Fin 2, f (shortVertex r 0 j) = f (shortVertex r 1 j)

-- note.tex, Section 3. The antisymmetric values are (B,C) and (-B,-C), with zeros elsewhere.
noncomputable def antisymmetricVector (r : ℕ) (B C : ℝ) :
    ThetaVertex (thetaLengths 3 3 r) → ℝ := by
  classical
  exact fun v =>
    if v = shortVertex r 0 0 then B else
    if v = shortVertex r 0 1 then C else
    if v = shortVertex r 1 0 then -B else
    if v = shortVertex r 1 1 then -C else 0

def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ∀ e : ℝ, (e = 1 ∨ e = -1) →
      let M := spectralMatrix (thetaGraph (thetaLengths 3 3 r)) e
      (∀ f, agreesOnCells r f → agreesOnCells r (M.mulVec f)) ∧
      (∀ f, (∀ g, agreesOnCells r g → dotProduct f g = 0) ↔
        ∃! bc : ℝ × ℝ, f = antisymmetricVector r bc.1 bc.2) ∧
      (∀ B C : ℝ, M.mulVec (antisymmetricVector r B C) =
        antisymmetricVector r (2 * B - e * C) (2 * C - e * B)) ∧
      (∀ value : ℝ, (∃ B C : ℝ, (B ≠ 0 ∨ C ≠ 0) ∧
        M.mulVec (antisymmetricVector r B C) = value • antisymmetricVector r B C) ↔
        value = 1 ∨ value = 3)
