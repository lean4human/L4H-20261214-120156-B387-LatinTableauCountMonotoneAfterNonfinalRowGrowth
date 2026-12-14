import Mathlib

/-- A partition is a weakly decreasing list of positive row lengths. -/
def DaughertyWideTableaux.IsPartition (shape : List ℕ) : Prop :=
  (∀ i : Fin shape.length, 0 < shape[i]) ∧
  (∀ i j : Fin shape.length, i ≤ j → shape[j] ≤ shape[i])

/-- Each row-deletion subpartition dominates its conjugate.
The first k columns of the subpartition contain `∑ min k rowLength` cells. -/
def DaughertyWideTableaux.IsWide (shape : List ℕ) : Prop :=
  DaughertyWideTableaux.IsPartition shape ∧
  ∀ rows : List ℕ, List.Sublist rows shape →
    ∀ k : ℕ, k ≤ rows.length →
      (rows.map (fun rowLength => min k rowLength)).sum ≤ (rows.take k).sum

/-- The fixed cells of the left-aligned diagram. -/
abbrev DaughertyWideTableaux.Cells (shape : List ℕ) :=
  (i : Fin shape.length) × Fin shape[i]

abbrev DaughertyWideTableaux.Filling (shape : List ℕ) :=
  DaughertyWideTableaux.Cells shape → ℤ

/-- The conjugate multiplicity of each integer symbol, extended by zero. -/
def DaughertyWideTableaux.conjugateMultiplicity (shape : List ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter
    (fun i : Fin shape.length => 1 ≤ s ∧ s ≤ (shape[i] : ℤ))).card

/-- Row and column distinctness, with the prescribed multiplicity of every symbol. -/
def DaughertyWideTableaux.IsLatin (shape : List ℕ)
    (T : DaughertyWideTableaux.Filling shape) : Prop :=
  (∀ i, Function.Injective (fun j => T ⟨i, j⟩)) ∧
  (∀ (i i' : Fin shape.length) (j : Fin shape[i]) (j' : Fin shape[i']),
    j.val = j'.val → T ⟨i, j⟩ = T ⟨i', j'⟩ → i = i') ∧
  (∀ s : ℤ,
    (Finset.univ.filter (fun c : DaughertyWideTableaux.Cells shape => T c = s)).card =
      DaughertyWideTableaux.conjugateMultiplicity shape s)

/-- The full count on fixed cells. The multiplicities force each entry to be a
positive integer bounded by the maximum row length, so the subtype is finite. -/
noncomputable def DaughertyWideTableaux.LT (shape : List ℕ) : ℕ :=
  Nat.card {T : DaughertyWideTableaux.Filling shape // DaughertyWideTableaux.IsLatin shape T}

/-- Counting and Constructing Latin Tableaux, Conjecture 6.1. The source uses
one-based row numbers. The corresponding `Fin` index starts at zero. -/
def wishpool_target_prop : Prop :=
  ∀ (lam mu : List ℕ), DaughertyWideTableaux.IsWide lam → DaughertyWideTableaux.IsWide mu →
    ∀ (hLength : lam.length = mu.length) (i : Fin lam.length),
      i.val + 1 < lam.length →
      lam[i] = mu[Fin.cast hLength i] + 1 →
      (∀ j : Fin lam.length, j ≠ i → lam[j] = mu[Fin.cast hLength j]) →
      DaughertyWideTableaux.LT mu ≤ DaughertyWideTableaux.LT lam
