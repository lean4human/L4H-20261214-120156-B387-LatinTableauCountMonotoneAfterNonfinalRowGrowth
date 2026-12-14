import Target

open DaughertyWideTableaux

theorem latin_entry_is_in_alphabet {shape : List ℕ} {T : Filling shape}
    (hT : IsLatin shape T) (cell : Cells shape) :
    1 ≤ T cell ∧ ∃ i : Fin shape.length, T cell ≤ (shape[i] : ℤ) := by
  classical
  have hasCell :
      (Finset.univ.filter (fun c : Cells shape => T c = T cell)).Nonempty :=
    ⟨cell, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard := Finset.card_pos.mpr hasCell
  rw [hT.2.2] at hcard
  unfold conjugateMultiplicity at hcard
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
  exact ⟨hlo, i, hhi⟩

theorem latin_symbol_row_iff {shape : List ℕ} {T : Filling shape} (hT : IsLatin shape T)
    (s : ℕ) (hs : 1 ≤ s) (i : Fin shape.length) :
    (∃ j : Fin shape[i], T ⟨i,j⟩ = (s : ℤ)) ↔ s ≤ shape[i] := by
  classical
  induction s using Nat.strong_induction_on generalizing i with
  | h s ih =>
    have tooShort (i : Fin shape.length) (hi : shape[i] < s) (j : Fin shape[i]) :
        T ⟨i,j⟩ ≠ (s : ℤ) := by
      have witness (a : Fin shape[i]) : ∃ col : Fin shape[i],
          T ⟨i,col⟩ = ((a.val + 1 : ℕ) : ℤ) :=
        (ih (a.val + 1) (by omega) (by omega) i).mpr a.isLt
      choose f hf using witness
      have hinj : Function.Injective f := by
        intro a b e
        apply Fin.ext
        have : ((a.val + 1 : ℕ) : ℤ) = ((b.val + 1 : ℕ) : ℤ) := by
          rw [← hf a, ← hf b, e]
        omega
      have hsurj := Finite.injective_iff_surjective.mp hinj
      obtain ⟨a, rfl⟩ := hsurj j
      rw [hf a]
      omega
    let hits : Finset (Cells shape) := Finset.univ.filter (fun c => T c = (s : ℤ))
    let rows : Finset (Fin shape.length) := Finset.univ.filter (fun j => s ≤ shape[j])
    let project : Cells shape → Fin shape.length := fun c => c.1
    have imageSubset : hits.image project ⊆ rows := by
      intro row hrow
      obtain ⟨⟨k,j⟩, hket, rfl⟩ := Finset.mem_image.mp hrow
      have he := (Finset.mem_filter.mp hket).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt (fun hlt => tooShort k hlt j he)⟩
    have projectInjective : Set.InjOn project hits := by
      rintro ⟨a,j⟩ hj ⟨b,k⟩ hk eq
      change a = b at eq
      subst b
      have hj' : T ⟨a,j⟩ = (s : ℤ) := (Finset.mem_filter.mp hj).2
      have hk' : T ⟨a,k⟩ = (s : ℤ) := (Finset.mem_filter.mp hk).2
      have jk := hT.1 a (hj'.trans hk'.symm)
      subst k
      rfl
    have hcount : hits.card = rows.card := by
      change (Finset.univ.filter (fun c : Cells shape => T c = (s : ℤ))).card = _
      rw [hT.2.2]
      have hsz : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
      simp [conjugateMultiplicity, rows, hsz]
    have hi_eq : hits.image project = rows :=
      Finset.eq_of_subset_of_card_le imageSubset (by
        rw [Finset.card_image_of_injOn projectInjective, hcount])
    constructor
    · rintro ⟨j, hj⟩
      exact le_of_not_gt (fun hlt => tooShort i hlt j hj)
    · intro hi
      have himem : i ∈ hits.image project := by
        rw [hi_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      obtain ⟨⟨a,j⟩, hhit, e⟩ := Finset.mem_image.mp himem
      change a = i at e
      subst a
      exact ⟨j, (Finset.mem_filter.mp hhit).2⟩

theorem latin_entry_le_row_length {shape : List ℕ} {T : Filling shape} (hT : IsLatin shape T)
    (c : Cells shape) : 1 ≤ T c ∧ T c ≤ (shape[c.1] : ℤ) := by
  have hp := (latin_entry_is_in_alphabet hT c).1
  have hn : 1 ≤ (T c).toNat := by omega
  have he : T c = ((T c).toNat : ℤ) := by omega
  have h := (latin_symbol_row_iff hT (T c).toNat hn c.1).mp ⟨c.2, he⟩
  exact ⟨hp, by omega⟩

def smallLatinShape : List ℕ := [6,5,5,3,2,1]
def largeLatinShape : List ℕ := [6,5,5,3,3,1]

private def rowCheck (rows : List ℕ) : Bool :=
  (List.range (rows.length+1)).all fun k =>
    decide ((rows.map fun n => min k n).sum ≤ (rows.take k).sum)

private theorem wide_of_check (shape : List ℕ) (h : IsPartition shape)
    (checked : shape.sublists.all rowCheck = true) : IsWide shape := by
  refine ⟨h, ?_⟩
  intro rows hrows k hk
  have rowok := List.all_eq_true.mp checked rows (List.mem_sublists.mpr hrows)
  have step := List.all_eq_true.mp rowok k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true step

theorem smallLatinShape_wide : IsWide smallLatinShape := by
  apply wide_of_check
  · unfold IsPartition
    decide
  · decide +kernel

theorem largeLatinShape_wide : IsWide largeLatinShape := by
  apply wide_of_check
  · unfold IsPartition
    decide
  · decide +kernel


abbrev Layout : List ℕ → Type
  | [] => Unit
  | n::rest => Equiv.Perm (Fin n) × Layout rest

def layoutRow : (shape : List ℕ) → Layout shape → (i : Fin shape.length) → Equiv.Perm (Fin shape[i])
  | [], _, i => Fin.elim0 i
  | n::rest, L, i =>
      Fin.cases (motive := fun i : Fin (n::rest).length => Equiv.Perm (Fin (n::rest)[i]))
        L.1 (fun j => layoutRow rest L.2 j) i

@[simp] theorem layoutRow_head {n : ℕ} {rest : List ℕ} (a : Equiv.Perm (Fin n)) (b : Layout rest) :
    layoutRow (n::rest) (a,b) 0 = a := rfl

@[simp] theorem layoutRow_tail {n : ℕ} {rest : List ℕ} (a : Equiv.Perm (Fin n)) (b : Layout rest)
    (i : Fin rest.length) : layoutRow (n::rest) (a,b) i.succ = layoutRow rest b i := by
  change Fin.cases (motive := fun j : Fin (n::rest).length => Equiv.Perm (Fin (n::rest)[j]))
    a (fun j => layoutRow rest b j) i.succ = _
  exact Fin.cases_succ i

def layoutFilling (shape : List ℕ) (c : Layout shape) : Filling shape :=
  fun z => ((layoutRow shape c z.1 z.2).val : ℤ) + 1

theorem layout_injective (shape : List ℕ) : Function.Injective (layoutFilling shape) := by
  induction shape with
  | nil => rintro ⟨⟩ ⟨⟩ _; rfl
  | cons n rest ih =>
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    apply Prod.ext
    · ext j
      change (a j).val = (c j).val
      have h := congrFun e ⟨0,j⟩
      change (↑(a j).val : ℤ) + 1 = ↑(c j).val + 1 at h
      omega
    · apply ih
      funext z
      have h := congrFun e ⟨z.1.succ,z.2⟩
      simpa [layoutFilling] using h

def LayoutColumns {shape : List ℕ} (T : Filling shape) : Prop :=
  ∀ (i i' : Fin shape.length) (j : Fin shape[i]) (j' : Fin shape[i']),
    j.val = j'.val → T ⟨i,j⟩ = T ⟨i',j'⟩ → i = i'

def compatible (n : ℕ) (rest : List ℕ) (a : Equiv.Perm (Fin n)) (b : Layout rest) : Prop :=
  ∀ (i : Fin rest.length) (j : Fin n) (k : Fin rest[i]),
    j.val = k.val → (a j).val ≠ (layoutRow rest b i k).val

instance (n : ℕ) (rest : List ℕ) (a : Equiv.Perm (Fin n)) (b : Layout rest) :
    Decidable (compatible n rest a b) := by
  unfold compatible
  infer_instance

def layoutEnum : (shape : List ℕ) → Finset (Layout shape)
  | [] => {()}
  | n::rest =>
    letI : Fintype (Equiv.Perm (Fin n)) := fintypePerm
    (Finset.univ ×ˢ layoutEnum rest).filter (fun p => compatible n rest p.1 p.2)

theorem mem_layoutEnum_iff (shape : List ℕ) (L : Layout shape) :
    L ∈ layoutEnum shape ↔ LayoutColumns (layoutFilling shape L) := by
  induction shape with
  | nil =>
    cases L
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      change () ∈ ({()} : Finset Unit)
      simp
  | cons n rest ih =>
    obtain ⟨a,b⟩ := L
    let : Fintype (Equiv.Perm (Fin n)) := fintypePerm
    change (a,b) ∈ (Finset.univ ×ˢ layoutEnum rest).filter (fun p => compatible n rest p.1 p.2) ↔ _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, ih]
    constructor
    · rintro ⟨ht, hc⟩ i i'
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
      · intros; rfl
      · intro j k ek ev
        exfalso
        have ee : (a j).val = (layoutRow rest b i' k).val := by
          simp only [layoutFilling, layoutRow_head, layoutRow_tail] at ev
          omega
        exact hc i' j k ek ee
      · intro j k ek ev
        exfalso
        have ee : (a k).val = (layoutRow rest b i j).val := by
          simp only [layoutFilling, layoutRow_head, layoutRow_tail] at ev
          omega
        exact hc i k j ek.symm ee
      · intro j k ek ev
        apply congrArg Fin.succ
        exact ht i i' j k ek (by simpa [layoutFilling] using ev)
    · intro hc
      constructor
      · intro i i' j k ek ev
        have hi := hc i.succ i'.succ j k ek (by simpa [layoutFilling] using ev)
        exact Fin.succ_inj.mp hi
      · intro i j k ek ev
        have same : layoutFilling (n::rest) (a,b) ⟨0,j⟩ =
            layoutFilling (n::rest) (a,b) ⟨i.succ,k⟩ := by
          simp only [layoutFilling, layoutRow_head, layoutRow_tail]
          exact congrArg (fun m : ℕ => (m : ℤ) + 1) ev
        have eq := hc 0 i.succ j k ek same
        have hh := congrArg Fin.val eq
        simp at hh

theorem layoutFilling_exists {shape : List ℕ} {T : Filling shape} (hT : IsLatin shape T) :
    ∃ L : Layout shape, layoutFilling shape L = T := by
  have rowPerm (i : Fin shape.length) :
      ∃ p : Equiv.Perm (Fin shape[i]), ∀ j : Fin shape[i], ((p j).val : ℤ) + 1 = T ⟨i,j⟩ := by
    let f (j : Fin shape[i]) : Fin shape[i] := ⟨(T ⟨i,j⟩).toNat - 1, by
      have h := latin_entry_le_row_length hT ⟨i,j⟩
      change 1 ≤ T ⟨i,j⟩ ∧ T ⟨i,j⟩ ≤ (shape[i] : ℤ) at h
      omega⟩
    have hf (j : Fin shape[i]) : ((f j).val : ℤ) + 1 = T ⟨i,j⟩ := by
      have h := latin_entry_le_row_length hT ⟨i,j⟩
      change (↑((T ⟨i,j⟩).toNat - 1) : ℤ) + 1 = _
      omega
    have inj : Function.Injective f := by
      intro a b e
      apply hT.1 i
      change T ⟨i,a⟩ = T ⟨i,b⟩
      rw [← hf a, ← hf b, e]
    exact ⟨Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩, hf⟩
  choose p hp using rowPerm
  have build : ∀ (shape : List ℕ) (p : ∀ i : Fin shape.length, Equiv.Perm (Fin shape[i])),
      ∃ L : Layout shape, ∀ i, layoutRow shape L i = p i := by
    intro s
    induction s with
    | nil =>
      intro f
      exact ⟨(), fun i => Fin.elim0 i⟩
    | cons n rest ih =>
      intro f
      obtain ⟨tail, ht⟩ := ih (fun i => f i.succ)
      refine ⟨(f 0, tail), ?_⟩
      intro i
      refine Fin.cases (motive := fun j => layoutRow (n :: rest) (f 0, tail) j = f j) rfl ?_ i
      intro j
      exact (layoutRow_tail (f 0) tail j).trans (ht j)
  obtain ⟨L, hL⟩ := build shape p
  refine ⟨L, ?_⟩
  funext z
  simp only [layoutFilling, hL]
  exact hp _ _

theorem layoutFilling_Latin {shape : List ℕ} (L : Layout shape)
    (hL : L ∈ layoutEnum shape) : IsLatin shape (layoutFilling shape L) := by
  classical
  let T := layoutFilling shape L
  refine ⟨?_, (mem_layoutEnum_iff shape L).mp hL, ?_⟩
  · intro i a b e
    apply (layoutRow shape L i).injective
    apply Fin.ext
    change (↑(layoutRow shape L i a).val : ℤ) + 1 =
      ↑(layoutRow shape L i b).val + 1 at e
    omega
  · intro s
    let hits : Finset (Cells shape) := Finset.univ.filter (fun z => T z = s)
    let project : Cells shape → Fin shape.length := fun z => z.1
    have projInj : Set.InjOn project hits := by
      rintro ⟨i,a⟩ ha ⟨j,b⟩ hb e
      change i = j at e
      subst j
      have h₁ : T ⟨i,a⟩ = s := (Finset.mem_filter.mp ha).2
      have h₂ : T ⟨i,b⟩ = s := (Finset.mem_filter.mp hb).2
      have ab : a = b := by
        apply (layoutRow shape L i).injective
        apply Fin.ext
        have he := h₁.trans h₂.symm
        change (↑(layoutRow shape L i a).val : ℤ) + 1 =
          ↑(layoutRow shape L i b).val + 1 at he
        omega
      subst b
      rfl
    have exactImage : hits.image project = Finset.univ.filter
        (fun i : Fin shape.length => 1 ≤ s ∧ s ≤ (shape[i] : ℤ)) := by
      ext i
      constructor
      · intro hi
        obtain ⟨⟨j,k⟩, hk, hj⟩ := Finset.mem_image.mp hi
        change j = i at hj
        subst j
        have he : T ⟨i,k⟩ = s := (Finset.mem_filter.mp hk).2
        have hb := (layoutRow shape L i k).isLt
        change (↑(layoutRow shape L i k).val : ℤ) + 1 = s at he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro hi
        have ⟨lo, hi⟩ := (Finset.mem_filter.mp hi).2
        let k : Fin shape[i] := ⟨s.toNat - 1, by omega⟩
        let j := (layoutRow shape L i).symm k
        refine Finset.mem_image.mpr ⟨⟨i,j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change (↑(layoutRow shape L i j).val : ℤ) + 1 = s
        rw [show layoutRow shape L i j = k from (layoutRow shape L i).apply_symm_apply k]
        change (↑(s.toNat - 1) : ℤ) + 1 = s
        omega
    change hits.card = _
    rw [← Finset.card_image_of_injOn projInj, exactImage]
    rfl

theorem count_eq_layout (shape : List ℕ) : DaughertyWideTableaux.LT shape = (layoutEnum shape).card := by
  classical
  let F : {L : Layout shape // L ∈ layoutEnum shape} → {T : Filling shape // IsLatin shape T} :=
    fun L => ⟨layoutFilling shape L.val, layoutFilling_Latin L.val L.prop⟩
  have inj : Function.Injective F := by
    intro a b e
    apply Subtype.ext
    apply layout_injective shape
    exact congrArg Subtype.val e
  have surj : Function.Surjective F := by
    rintro ⟨T,hT⟩
    obtain ⟨L, he⟩ := layoutFilling_exists hT
    have mem : L ∈ layoutEnum shape := (mem_layoutEnum_iff shape L).mpr (he ▸ hT.2.1)
    exact ⟨⟨L,mem⟩, Subtype.ext he⟩
  unfold DaughertyWideTableaux.LT
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]



def rowWords (n : ℕ) : List (List ℕ) := (List.range n).permutations'

def wordsCompatible (head : List ℕ) (tail : List (List ℕ)) : Bool :=
  tail.all fun row => (head.zip row).all fun item => item.1 != item.2

private def wordExtensions (n : ℕ) (tail : List (List ℕ)) : List (List (List ℕ)) :=
  ((rowWords n).filter fun head => wordsCompatible head tail).map (fun head => head :: tail)

def wordsEnum : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | n :: rest => (wordsEnum rest).flatMap (wordExtensions n)



def permWord {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun j => (p j).val

private theorem permWord_inj {n : ℕ} : Function.Injective (@permWord n) := by
  intro p q he
  ext j
  have hp : j.val < (permWord p).length := by simp [permWord]
  have hq : j.val < (permWord q).length := by simp [permWord]
  have ee := congrArg (fun l : List ℕ => l[j.val]?) he
  rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq, Option.some.injEq] at ee
  simpa [permWord] using ee

private theorem ofFnFin_eq_range (n : ℕ) : (List.ofFn fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_range]

private theorem permWord_mem {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permWord p ∈ rowWords n := by
  apply List.mem_permutations'.mpr
  rw [← ofFnFin_eq_range]
  exact p.ofFn_comp_perm Fin.val

private theorem permWord_exists {n : ℕ} {word : List ℕ} (h : word ∈ rowWords n) :
    ∃ p : Equiv.Perm (Fin n), permWord p = word := by
  have hp : word.Perm (List.range n) := List.mem_permutations'.mp h
  have hn : word.length = n := by simpa using hp.length_eq
  have nd : word.Nodup := hp.nodup_iff.mpr List.nodup_range
  let f (j : Fin n) : Fin n :=
    ⟨word[j.val]'(by omega), List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem (by omega)))⟩
  have hinj : Function.Injective f := by
    intro a b eq
    have ea := congrArg Fin.val eq
    apply Fin.ext
    exact nd.getElem_inj_iff.mp ea
  let p := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨p, ?_⟩
  apply List.ext_getElem
  · simpa [permWord] using hn.symm
  · intro i hi hj
    have hi' : i < (List.ofFn fun j : Fin n => (p j).val).length := by
      rw [List.length_ofFn]
      omega
    change (List.ofFn fun j : Fin n => (p j).val)[i]'hi' = _
    rw [List.getElem_ofFn]
    rfl

def layoutWords : (shape : List ℕ) → Layout shape → List (List ℕ)
  | [], _ => []
  | _::rest, L => permWord L.1 :: layoutWords rest L.2

private theorem layoutWords_injective (shape : List ℕ) :
    Function.Injective (layoutWords shape) := by
  induction shape with
  | nil => rintro ⟨⟩ ⟨⟩ _; rfl
  | cons n rest ih =>
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change permWord a :: layoutWords rest b = permWord c :: layoutWords rest d at he
    have hh := List.cons.inj he
    exact Prod.ext (permWord_inj hh.1) (ih hh.2)

private theorem layoutWords_ofFn (shape : List ℕ) (L : Layout shape) :
    layoutWords shape L = List.ofFn (fun i : Fin shape.length => permWord (layoutRow shape L i)) := by
  induction shape with
  | nil => simp [layoutWords]
  | cons n rest ih =>
    obtain ⟨a,b⟩ := L
    rw [List.ofFn_succ]
    change permWord a :: layoutWords rest b = _
    simp only [layoutRow_head, layoutRow_tail, ih]
    rfl

private theorem zip_conflict_iff {n m : ℕ} (a : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin m)) :
    ((permWord a).zip (permWord b)).all (fun item => item.1 != item.2) = true ↔
      ∀ (j : Fin n) (k : Fin m), j.val = k.val → (a j).val ≠ (b k).val := by
  simp only [List.all_eq_true, bne_iff_ne, List.forall_mem_iff_getElem,
    List.length_zip, List.getElem_zip, permWord, List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro h j k he e
    have hi : j.val < min n m := lt_min j.isLt (he ▸ k.isLt)
    have he' : (⟨j.val, lt_of_lt_of_le hi (min_le_right _ _)⟩ : Fin m) = k := Fin.ext he
    exact h j.val hi (by simpa [he'] using e)
  · intro h i hi
    exact h ⟨i, lt_of_lt_of_le hi (min_le_left _ _)⟩
      ⟨i, lt_of_lt_of_le hi (min_le_right _ _)⟩ rfl

private theorem words_compatible_iff (n : ℕ) (rest : List ℕ) (a : Equiv.Perm (Fin n)) (b : Layout rest) :
    wordsCompatible (permWord a) (layoutWords rest b) = true ↔ compatible n rest a b := by
  rw [layoutWords_ofFn]
  rw [wordsCompatible, List.all_eq_true, List.forall_mem_ofFn_iff]
  simp only [zip_conflict_iff, compatible]

private theorem mem_layoutEnum_cons (n : ℕ) (rest : List ℕ)
    (a : Equiv.Perm (Fin n)) (b : Layout rest) :
    (a,b) ∈ layoutEnum (n::rest) ↔ b ∈ layoutEnum rest ∧ compatible n rest a b := by
  let : Fintype (Equiv.Perm (Fin n)) := fintypePerm
  change (a,b) ∈ ((Finset.univ ×ˢ layoutEnum rest).filter (fun p => compatible n rest p.1 p.2)) ↔ _
  simp

private theorem wordsEnum_iff (shape : List ℕ) (code : List (List ℕ)) :
    code ∈ wordsEnum shape ↔ ∃ L ∈ layoutEnum shape, layoutWords shape L = code := by
  induction shape generalizing code with
  | nil =>
    change code ∈ ([[]] : List (List (List ℕ))) ↔
      ∃ L : Unit, L ∈ ({()} : Finset Unit) ∧ ([] : List (List ℕ)) = code
    simp [eq_comm]
  | cons n rest ih =>
    constructor
    · intro h
      rw [wordsEnum] at h
      obtain ⟨bottom, hb, hrow⟩ := List.mem_flatMap.mp h
      obtain ⟨top, htop, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨hword, hcompat⟩ := List.mem_filter.mp htop
      obtain ⟨a, rfl⟩ := permWord_exists hword
      obtain ⟨b, hBottom, rfl⟩ := (ih bottom).mp hb
      exact ⟨(a,b), (mem_layoutEnum_cons n rest a b).mpr
        ⟨hBottom, (words_compatible_iff n rest a b).mp hcompat⟩, rfl⟩
    · rintro ⟨L, h, he⟩
      obtain ⟨a,b⟩ := L
      subst code
      obtain ⟨hb, ha⟩ := (mem_layoutEnum_cons n rest a b).mp h
      rw [wordsEnum]
      apply List.mem_flatMap.mpr
      refine ⟨layoutWords rest b, (ih _).mpr ⟨b,hb,rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨permWord a,
        List.mem_filter.mpr ⟨permWord_mem a, (words_compatible_iff n rest a b).mpr ha⟩, rfl⟩

theorem wordCount_correct (shape : List ℕ) :
    DaughertyWideTableaux.LT shape = (wordsEnum shape).toFinset.card := by
  rw [count_eq_layout, ← Finset.card_image_of_injective _ (layoutWords_injective shape)]
  congr 1
  ext code
  rw [List.mem_toFinset, wordsEnum_iff]
  exact Finset.mem_image

private theorem wordsEnum_nodup (shape : List ℕ) : (wordsEnum shape).Nodup := by
  induction shape with
  | nil => simp [wordsEnum]
  | cons n rest ih =>
    rw [wordsEnum, List.nodup_flatMap]
    constructor
    · intro tail _
      have hn : (rowWords n).Nodup :=
        (List.permutations_perm_permutations' _).nodup_iff.mp
          (List.nodup_permutations _ List.nodup_range)
      exact (hn.filter _).map (fun _ _ h => (List.cons.inj h).1)
    · exact ih.imp (fun {a b} h v ha hb => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨_, _, he⟩ := List.mem_map.mp hb
        exact h (List.cons.inj he).2.symm)

/-- The kernel checks one list of admissible extensions for each fixed lower filling. -/
private theorem base_words : wordsEnum [] = [[]] := rfl


private theorem small_row_1_block_1 :
    wordExtensions 1 [] = [[[0]]] := rfl

private theorem small_suffix_1 :
    wordsEnum [1] =
      [[[0]]] := by
  rewrite [wordsEnum, base_words]
  simp only [List.flatMap_cons, List.flatMap_nil, small_row_1_block_1,
      List.append_nil]

private theorem small_row_2_block_1 :
    wordExtensions 2 [[0]] = [[[1, 0], [0]]] := rfl

private theorem small_suffix_2 :
    wordsEnum [2, 1] =
      [[[1, 0], [0]]] := by
  rewrite [wordsEnum, small_suffix_1]
  simp only [List.flatMap_cons, List.flatMap_nil, small_row_2_block_1,
      List.append_nil]

private theorem small_row_3_block_1 :
    wordExtensions 3 [[1, 0], [0]] = [[[2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_suffix_3 :
    wordsEnum [3, 2, 1] =
      [[[2, 1, 0], [1, 0], [0]]] := by
  rewrite [wordsEnum, small_suffix_2]
  simp only [List.flatMap_cons, List.flatMap_nil, small_row_3_block_1,
      List.append_nil]

private theorem small_row_4_block_1 :
    wordExtensions 5 [[2, 1, 0], [1, 0], [0]] =
      [[[3, 2, 1, 0, 4], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 1, 4, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 1, 0, 3], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 1, 3, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_suffix_4 :
    wordsEnum [5, 3, 2, 1] =
      [[[3, 2, 1, 0, 4], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 1, 4, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 1, 0, 3], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 1, 3, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]]] := by
  rewrite [wordsEnum, small_suffix_3]
  simp only [List.flatMap_cons, List.flatMap_nil, small_row_4_block_1,
      List.append_nil]

private theorem small_row_5_block_1 :
    wordExtensions 5 [[3, 2, 1, 0, 4], [2, 1, 0], [1, 0], [0]] = [[[4, 3, 2, 1, 0], [3, 2, 1, 0, 4], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_2 :
    wordExtensions 5 [[3, 2, 1, 4, 0], [2, 1, 0], [1, 0], [0]] = [[[4, 3, 2, 0, 1], [3, 2, 1, 4, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_3 :
    wordExtensions 5 [[3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]] =
      [[[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 1, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_4 :
    wordExtensions 5 [[3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]] =
      [[[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 0, 1], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_5 :
    wordExtensions 5 [[3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]] =
      [[[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_6 :
    wordExtensions 5 [[3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]] =
      [[[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_7 :
    wordExtensions 5 [[3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]] =
      [[[4, 2, 1, 3, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 1, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 2, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_8 :
    wordExtensions 5 [[3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]] =
      [[[4, 2, 1, 0, 3], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 0, 1], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 0, 2], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_9 :
    wordExtensions 5 [[4, 2, 1, 0, 3], [2, 1, 0], [1, 0], [0]] = [[[3, 4, 2, 1, 0], [4, 2, 1, 0, 3], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_10 :
    wordExtensions 5 [[4, 2, 1, 3, 0], [2, 1, 0], [1, 0], [0]] = [[[3, 4, 2, 0, 1], [4, 2, 1, 3, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_11 :
    wordExtensions 5 [[4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]] =
      [[[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 1, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_12 :
    wordExtensions 5 [[4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]] =
      [[[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 0, 1], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_13 :
    wordExtensions 5 [[4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]] =
      [[[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_14 :
    wordExtensions 5 [[4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]] =
      [[[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_15 :
    wordExtensions 5 [[4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]] =
      [[[3, 2, 1, 4, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 1, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 2, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_row_5_block_16 :
    wordExtensions 5 [[4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]] =
      [[[3, 2, 1, 0, 4], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 0, 1], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 0, 2], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]]] := rfl

private theorem small_suffix_5 :
    wordsEnum [5, 5, 3, 2, 1] =
      [[[4, 3, 2, 1, 0], [3, 2, 1, 0, 4], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 0, 1], [3, 2, 1, 4, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 1, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 0, 1], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 2, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 1, 3, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 1, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 2, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 1, 0, 3], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 2, 3, 0, 1], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[4, 3, 1, 0, 2], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 1, 0], [4, 2, 1, 0, 3], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 0, 1], [4, 2, 1, 3, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 1, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 0, 1], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 2, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 1, 4, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 1, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 2, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 1, 0, 4], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 2, 4, 0, 1], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]],
      [[3, 4, 1, 0, 2], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]]] := by
  rewrite [wordsEnum, small_suffix_4]
  simp only [List.flatMap_cons, List.flatMap_nil, small_row_5_block_1,
      small_row_5_block_2, small_row_5_block_3, small_row_5_block_4, small_row_5_block_5, small_row_5_block_6,
      small_row_5_block_7, small_row_5_block_8, small_row_5_block_9, small_row_5_block_10, small_row_5_block_11,
      small_row_5_block_12, small_row_5_block_13, small_row_5_block_14, small_row_5_block_15, small_row_5_block_16,
      List.append_nil]
  rfl

private theorem small_row_6_block_1 :
    (wordExtensions 6 [[4, 3, 2, 1, 0], [3, 2, 1, 0, 4], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_2 :
    (wordExtensions 6 [[4, 3, 2, 0, 1], [3, 2, 1, 4, 0], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_3 :
    (wordExtensions 6 [[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_4 :
    (wordExtensions 6 [[4, 3, 2, 1, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_5 :
    (wordExtensions 6 [[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_6 :
    (wordExtensions 6 [[4, 3, 2, 0, 1], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_7 :
    (wordExtensions 6 [[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_8 :
    (wordExtensions 6 [[4, 3, 2, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_9 :
    (wordExtensions 6 [[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_10 :
    (wordExtensions 6 [[4, 3, 2, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_11 :
    (wordExtensions 6 [[4, 2, 1, 3, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_12 :
    (wordExtensions 6 [[4, 2, 3, 1, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_13 :
    (wordExtensions 6 [[4, 3, 1, 2, 0], [3, 4, 2, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_14 :
    (wordExtensions 6 [[4, 2, 1, 0, 3], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_15 :
    (wordExtensions 6 [[4, 2, 3, 0, 1], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_16 :
    (wordExtensions 6 [[4, 3, 1, 0, 2], [3, 4, 2, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_17 :
    (wordExtensions 6 [[3, 4, 2, 1, 0], [4, 2, 1, 0, 3], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_18 :
    (wordExtensions 6 [[3, 4, 2, 0, 1], [4, 2, 1, 3, 0], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_19 :
    (wordExtensions 6 [[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_20 :
    (wordExtensions 6 [[3, 4, 2, 1, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_21 :
    (wordExtensions 6 [[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_22 :
    (wordExtensions 6 [[3, 4, 2, 0, 1], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_23 :
    (wordExtensions 6 [[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_24 :
    (wordExtensions 6 [[3, 4, 2, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_25 :
    (wordExtensions 6 [[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_26 :
    (wordExtensions 6 [[3, 4, 2, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_27 :
    (wordExtensions 6 [[3, 2, 1, 4, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_28 :
    (wordExtensions 6 [[3, 2, 4, 1, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_29 :
    (wordExtensions 6 [[3, 4, 1, 2, 0], [4, 3, 2, 0, 1], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_30 :
    (wordExtensions 6 [[3, 2, 1, 0, 4], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 1 := by decide +kernel

private theorem small_row_6_block_31 :
    (wordExtensions 6 [[3, 2, 4, 0, 1], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_row_6_block_32 :
    (wordExtensions 6 [[3, 4, 1, 0, 2], [4, 3, 2, 1, 0], [2, 1, 0], [1, 0], [0]]).length = 2 := by decide +kernel

private theorem small_words_length :
    (wordsEnum [6, 5, 5, 3, 2, 1]).length = 56 := by
  rewrite [wordsEnum, small_suffix_5]
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append,
      small_row_6_block_1, small_row_6_block_2, small_row_6_block_3, small_row_6_block_4, small_row_6_block_5,
      small_row_6_block_6, small_row_6_block_7, small_row_6_block_8, small_row_6_block_9, small_row_6_block_10,
      small_row_6_block_11, small_row_6_block_12, small_row_6_block_13, small_row_6_block_14, small_row_6_block_15,
      small_row_6_block_16, small_row_6_block_17, small_row_6_block_18, small_row_6_block_19, small_row_6_block_20,
      small_row_6_block_21, small_row_6_block_22, small_row_6_block_23, small_row_6_block_24, small_row_6_block_25,
      small_row_6_block_26, small_row_6_block_27, small_row_6_block_28, small_row_6_block_29, small_row_6_block_30,
      small_row_6_block_31, small_row_6_block_32, List.length_nil, Nat.reduceAdd]

private theorem words_count_small : (wordsEnum smallLatinShape).toFinset.card = 56 := by
  rw [List.toFinset_card_of_nodup (wordsEnum_nodup _)]
  exact small_words_length

private theorem large_suffix_1 :
    wordsEnum [1] =
      [[[0]]] := by
  rewrite [wordsEnum, base_words]
  simp only [List.flatMap_cons, List.flatMap_nil, small_row_1_block_1,
      List.append_nil]

private theorem large_row_2_block_1 :
    wordExtensions 3 [[0]] = [[[1, 0, 2], [0]], [[1, 2, 0], [0]], [[2, 0, 1], [0]], [[2, 1, 0], [0]]] := rfl

private theorem large_suffix_2 :
    wordsEnum [3, 1] =
      [[[1, 0, 2], [0]],
      [[1, 2, 0], [0]],
      [[2, 0, 1], [0]],
      [[2, 1, 0], [0]]] := by
  rewrite [wordsEnum, large_suffix_1]
  simp only [List.flatMap_cons, List.flatMap_nil, large_row_2_block_1,
      List.append_nil]

private theorem large_row_3_block_1 :
    wordExtensions 3 [[1, 0, 2], [0]] = [[[2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_3_block_2 :
    wordExtensions 3 [[1, 2, 0], [0]] = [[[2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_3_block_3 :
    wordExtensions 3 [[2, 0, 1], [0]] = [[[1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_3_block_4 :
    wordExtensions 3 [[2, 1, 0], [0]] = [[[1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_suffix_3 :
    wordsEnum [3, 3, 1] =
      [[[2, 1, 0], [1, 0, 2], [0]],
      [[2, 0, 1], [1, 2, 0], [0]],
      [[1, 2, 0], [2, 0, 1], [0]],
      [[1, 0, 2], [2, 1, 0], [0]]] := by
  rewrite [wordsEnum, large_suffix_2]
  simp only [List.flatMap_cons, List.flatMap_nil, large_row_3_block_1,
      large_row_3_block_2, large_row_3_block_3, large_row_3_block_4, List.append_nil]
  rfl

private theorem large_row_4_block_1 :
    wordExtensions 5 [[2, 1, 0], [1, 0, 2], [0]] =
      [[[3, 2, 1, 0, 4], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 1, 4, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 4, 0, 1], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 4, 1, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 4, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 4, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 1, 0, 3], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 1, 3, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 3, 0, 1], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 3, 1, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 3, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 3, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_4_block_2 :
    wordExtensions 5 [[2, 0, 1], [1, 2, 0], [0]] =
      [[[3, 1, 2, 0, 4], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 2, 4, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 4, 0, 2], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 4, 2, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 4, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 4, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 2, 0, 3], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 2, 3, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 3, 0, 2], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 3, 2, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 3, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 3, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_4_block_3 :
    wordExtensions 5 [[1, 2, 0], [2, 0, 1], [0]] =
      [[[3, 1, 2, 0, 4], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 2, 4, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 4, 0, 2], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 4, 2, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 4, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 4, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 2, 0, 3], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 2, 3, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 3, 0, 2], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 3, 2, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 3, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 3, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_4_block_4 :
    wordExtensions 5 [[1, 0, 2], [2, 1, 0], [0]] =
      [[[3, 2, 1, 0, 4], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 1, 4, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 4, 0, 1], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 4, 1, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 4, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 4, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 1, 0, 3], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 1, 3, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 3, 0, 1], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 3, 1, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 3, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 3, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_suffix_4 :
    wordsEnum [5, 3, 3, 1] =
      [[[3, 2, 1, 0, 4], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 1, 4, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 4, 0, 1], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 4, 1, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 4, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 4, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 1, 0, 3], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 1, 3, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 3, 0, 1], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 3, 1, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 3, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 3, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 1, 2, 0, 4], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 2, 4, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 4, 0, 2], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 4, 2, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 4, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 4, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 2, 0, 3], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 2, 3, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 3, 0, 2], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 3, 2, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 3, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 3, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 2, 0, 4], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 2, 4, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 4, 0, 2], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 4, 2, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 4, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 4, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 2, 0, 3], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 2, 3, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 3, 0, 2], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 3, 2, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 3, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 3, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 2, 1, 0, 4], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 1, 4, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 4, 0, 1], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 4, 1, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 4, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 4, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 1, 0, 3], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 1, 3, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 3, 0, 1], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 3, 1, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 3, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 3, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]]] := by
  rewrite [wordsEnum, large_suffix_3]
  simp only [List.flatMap_cons, List.flatMap_nil, large_row_4_block_1,
      large_row_4_block_2, large_row_4_block_3, large_row_4_block_4, List.append_nil]
  rfl

private theorem large_row_5_block_1 :
    wordExtensions 5 [[3, 2, 1, 0, 4], [2, 1, 0], [1, 0, 2], [0]] = [] := rfl

private theorem large_row_5_block_2 :
    wordExtensions 5 [[3, 2, 1, 4, 0], [2, 1, 0], [1, 0, 2], [0]] = [] := rfl

private theorem large_row_5_block_3 :
    wordExtensions 5 [[3, 2, 4, 0, 1], [2, 1, 0], [1, 0, 2], [0]] = [[[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_4 :
    wordExtensions 5 [[3, 2, 4, 1, 0], [2, 1, 0], [1, 0, 2], [0]] = [[[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_5 :
    wordExtensions 5 [[3, 4, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]] = [[[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_6 :
    wordExtensions 5 [[3, 4, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]] = [[[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_7 :
    wordExtensions 5 [[4, 2, 1, 0, 3], [2, 1, 0], [1, 0, 2], [0]] = [] := rfl

private theorem large_row_5_block_8 :
    wordExtensions 5 [[4, 2, 1, 3, 0], [2, 1, 0], [1, 0, 2], [0]] = [] := rfl

private theorem large_row_5_block_9 :
    wordExtensions 5 [[4, 2, 3, 0, 1], [2, 1, 0], [1, 0, 2], [0]] = [[[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_10 :
    wordExtensions 5 [[4, 2, 3, 1, 0], [2, 1, 0], [1, 0, 2], [0]] = [[[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_11 :
    wordExtensions 5 [[4, 3, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]] = [[[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_12 :
    wordExtensions 5 [[4, 3, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]] = [[[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]]] := rfl

private theorem large_row_5_block_13 :
    wordExtensions 5 [[3, 1, 2, 0, 4], [2, 0, 1], [1, 2, 0], [0]] = [] := rfl

private theorem large_row_5_block_14 :
    wordExtensions 5 [[3, 1, 2, 4, 0], [2, 0, 1], [1, 2, 0], [0]] = [] := rfl

private theorem large_row_5_block_15 :
    wordExtensions 5 [[3, 1, 4, 0, 2], [2, 0, 1], [1, 2, 0], [0]] = [[[4, 3, 2, 1, 0], [3, 1, 4, 0, 2], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_16 :
    wordExtensions 5 [[3, 1, 4, 2, 0], [2, 0, 1], [1, 2, 0], [0]] = [[[4, 3, 2, 0, 1], [3, 1, 4, 2, 0], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_17 :
    wordExtensions 5 [[3, 4, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]] = [[[4, 1, 3, 2, 0], [3, 4, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_18 :
    wordExtensions 5 [[3, 4, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]] = [[[4, 1, 3, 0, 2], [3, 4, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_19 :
    wordExtensions 5 [[4, 1, 2, 0, 3], [2, 0, 1], [1, 2, 0], [0]] = [] := rfl

private theorem large_row_5_block_20 :
    wordExtensions 5 [[4, 1, 2, 3, 0], [2, 0, 1], [1, 2, 0], [0]] = [] := rfl

private theorem large_row_5_block_21 :
    wordExtensions 5 [[4, 1, 3, 0, 2], [2, 0, 1], [1, 2, 0], [0]] = [[[3, 4, 2, 1, 0], [4, 1, 3, 0, 2], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_22 :
    wordExtensions 5 [[4, 1, 3, 2, 0], [2, 0, 1], [1, 2, 0], [0]] = [[[3, 4, 2, 0, 1], [4, 1, 3, 2, 0], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_23 :
    wordExtensions 5 [[4, 3, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]] = [[[3, 1, 4, 2, 0], [4, 3, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_24 :
    wordExtensions 5 [[4, 3, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]] = [[[3, 1, 4, 0, 2], [4, 3, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]]] := rfl

private theorem large_row_5_block_25 :
    wordExtensions 5 [[3, 1, 2, 0, 4], [1, 2, 0], [2, 0, 1], [0]] = [] := rfl

private theorem large_row_5_block_26 :
    wordExtensions 5 [[3, 1, 2, 4, 0], [1, 2, 0], [2, 0, 1], [0]] = [] := rfl

private theorem large_row_5_block_27 :
    wordExtensions 5 [[3, 1, 4, 0, 2], [1, 2, 0], [2, 0, 1], [0]] = [[[4, 3, 2, 1, 0], [3, 1, 4, 0, 2], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_28 :
    wordExtensions 5 [[3, 1, 4, 2, 0], [1, 2, 0], [2, 0, 1], [0]] = [[[4, 3, 2, 0, 1], [3, 1, 4, 2, 0], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_29 :
    wordExtensions 5 [[3, 4, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]] = [[[4, 1, 3, 2, 0], [3, 4, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_30 :
    wordExtensions 5 [[3, 4, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]] = [[[4, 1, 3, 0, 2], [3, 4, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_31 :
    wordExtensions 5 [[4, 1, 2, 0, 3], [1, 2, 0], [2, 0, 1], [0]] = [] := rfl

private theorem large_row_5_block_32 :
    wordExtensions 5 [[4, 1, 2, 3, 0], [1, 2, 0], [2, 0, 1], [0]] = [] := rfl

private theorem large_row_5_block_33 :
    wordExtensions 5 [[4, 1, 3, 0, 2], [1, 2, 0], [2, 0, 1], [0]] = [[[3, 4, 2, 1, 0], [4, 1, 3, 0, 2], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_34 :
    wordExtensions 5 [[4, 1, 3, 2, 0], [1, 2, 0], [2, 0, 1], [0]] = [[[3, 4, 2, 0, 1], [4, 1, 3, 2, 0], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_35 :
    wordExtensions 5 [[4, 3, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]] = [[[3, 1, 4, 2, 0], [4, 3, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_36 :
    wordExtensions 5 [[4, 3, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]] = [[[3, 1, 4, 0, 2], [4, 3, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]]] := rfl

private theorem large_row_5_block_37 :
    wordExtensions 5 [[3, 2, 1, 0, 4], [1, 0, 2], [2, 1, 0], [0]] = [] := rfl

private theorem large_row_5_block_38 :
    wordExtensions 5 [[3, 2, 1, 4, 0], [1, 0, 2], [2, 1, 0], [0]] = [] := rfl

private theorem large_row_5_block_39 :
    wordExtensions 5 [[3, 2, 4, 0, 1], [1, 0, 2], [2, 1, 0], [0]] = [[[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_row_5_block_40 :
    wordExtensions 5 [[3, 2, 4, 1, 0], [1, 0, 2], [2, 1, 0], [0]] = [[[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_row_5_block_41 :
    wordExtensions 5 [[3, 4, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]] = [[[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_row_5_block_42 :
    wordExtensions 5 [[3, 4, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]] = [[[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_row_5_block_43 :
    wordExtensions 5 [[4, 2, 1, 0, 3], [1, 0, 2], [2, 1, 0], [0]] = [] := rfl

private theorem large_row_5_block_44 :
    wordExtensions 5 [[4, 2, 1, 3, 0], [1, 0, 2], [2, 1, 0], [0]] = [] := rfl

private theorem large_row_5_block_45 :
    wordExtensions 5 [[4, 2, 3, 0, 1], [1, 0, 2], [2, 1, 0], [0]] = [[[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_row_5_block_46 :
    wordExtensions 5 [[4, 2, 3, 1, 0], [1, 0, 2], [2, 1, 0], [0]] = [[[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_row_5_block_47 :
    wordExtensions 5 [[4, 3, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]] = [[[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_row_5_block_48 :
    wordExtensions 5 [[4, 3, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]] = [[[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]]] := rfl

private theorem large_suffix_5 :
    wordsEnum [5, 5, 3, 3, 1] =
      [[[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]],
      [[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]],
      [[4, 3, 2, 1, 0], [3, 1, 4, 0, 2], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 3, 2, 0, 1], [3, 1, 4, 2, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 3, 2, 0], [3, 4, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 1, 3, 0, 2], [3, 4, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 4, 2, 1, 0], [4, 1, 3, 0, 2], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 4, 2, 0, 1], [4, 1, 3, 2, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 4, 2, 0], [4, 3, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]],
      [[3, 1, 4, 0, 2], [4, 3, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]],
      [[4, 3, 2, 1, 0], [3, 1, 4, 0, 2], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 3, 2, 0, 1], [3, 1, 4, 2, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 3, 2, 0], [3, 4, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 1, 3, 0, 2], [3, 4, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 4, 2, 1, 0], [4, 1, 3, 0, 2], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 4, 2, 0, 1], [4, 1, 3, 2, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 4, 2, 0], [4, 3, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]],
      [[3, 1, 4, 0, 2], [4, 3, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]],
      [[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]],
      [[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]],
      [[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]]] := by
  rewrite [wordsEnum, large_suffix_4]
  simp only [List.flatMap_cons, List.flatMap_nil, large_row_5_block_1,
      large_row_5_block_2, large_row_5_block_3, large_row_5_block_4, large_row_5_block_5, large_row_5_block_6,
      large_row_5_block_7, large_row_5_block_8, large_row_5_block_9, large_row_5_block_10, large_row_5_block_11,
      large_row_5_block_12, large_row_5_block_13, large_row_5_block_14, large_row_5_block_15, large_row_5_block_16,
      large_row_5_block_17, large_row_5_block_18, large_row_5_block_19, large_row_5_block_20, large_row_5_block_21,
      large_row_5_block_22, large_row_5_block_23, large_row_5_block_24, large_row_5_block_25, large_row_5_block_26,
      large_row_5_block_27, large_row_5_block_28, large_row_5_block_29, large_row_5_block_30, large_row_5_block_31,
      large_row_5_block_32, large_row_5_block_33, large_row_5_block_34, large_row_5_block_35, large_row_5_block_36,
      large_row_5_block_37, large_row_5_block_38, large_row_5_block_39, large_row_5_block_40, large_row_5_block_41,
      large_row_5_block_42, large_row_5_block_43, large_row_5_block_44, large_row_5_block_45, large_row_5_block_46,
      large_row_5_block_47, large_row_5_block_48, List.nil_append, List.append_nil]
  rfl

private theorem large_row_6_block_1 :
    (wordExtensions 6 [[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_2 :
    (wordExtensions 6 [[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_3 :
    (wordExtensions 6 [[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_4 :
    (wordExtensions 6 [[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_5 :
    (wordExtensions 6 [[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_6 :
    (wordExtensions 6 [[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_7 :
    (wordExtensions 6 [[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_8 :
    (wordExtensions 6 [[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [2, 1, 0], [1, 0, 2], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_9 :
    (wordExtensions 6 [[4, 3, 2, 1, 0], [3, 1, 4, 0, 2], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_10 :
    (wordExtensions 6 [[4, 3, 2, 0, 1], [3, 1, 4, 2, 0], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_11 :
    (wordExtensions 6 [[4, 1, 3, 2, 0], [3, 4, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_12 :
    (wordExtensions 6 [[4, 1, 3, 0, 2], [3, 4, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_13 :
    (wordExtensions 6 [[3, 4, 2, 1, 0], [4, 1, 3, 0, 2], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_14 :
    (wordExtensions 6 [[3, 4, 2, 0, 1], [4, 1, 3, 2, 0], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_15 :
    (wordExtensions 6 [[3, 1, 4, 2, 0], [4, 3, 2, 0, 1], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_16 :
    (wordExtensions 6 [[3, 1, 4, 0, 2], [4, 3, 2, 1, 0], [2, 0, 1], [1, 2, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_17 :
    (wordExtensions 6 [[4, 3, 2, 1, 0], [3, 1, 4, 0, 2], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_18 :
    (wordExtensions 6 [[4, 3, 2, 0, 1], [3, 1, 4, 2, 0], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_19 :
    (wordExtensions 6 [[4, 1, 3, 2, 0], [3, 4, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_20 :
    (wordExtensions 6 [[4, 1, 3, 0, 2], [3, 4, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_21 :
    (wordExtensions 6 [[3, 4, 2, 1, 0], [4, 1, 3, 0, 2], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_22 :
    (wordExtensions 6 [[3, 4, 2, 0, 1], [4, 1, 3, 2, 0], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_23 :
    (wordExtensions 6 [[3, 1, 4, 2, 0], [4, 3, 2, 0, 1], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_24 :
    (wordExtensions 6 [[3, 1, 4, 0, 2], [4, 3, 2, 1, 0], [1, 2, 0], [2, 0, 1], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_25 :
    (wordExtensions 6 [[4, 3, 1, 2, 0], [3, 2, 4, 0, 1], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_26 :
    (wordExtensions 6 [[4, 3, 1, 0, 2], [3, 2, 4, 1, 0], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_27 :
    (wordExtensions 6 [[4, 2, 3, 1, 0], [3, 4, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_28 :
    (wordExtensions 6 [[4, 2, 3, 0, 1], [3, 4, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_29 :
    (wordExtensions 6 [[3, 4, 1, 2, 0], [4, 2, 3, 0, 1], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_30 :
    (wordExtensions 6 [[3, 4, 1, 0, 2], [4, 2, 3, 1, 0], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_31 :
    (wordExtensions 6 [[3, 2, 4, 1, 0], [4, 3, 1, 0, 2], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_row_6_block_32 :
    (wordExtensions 6 [[3, 2, 4, 0, 1], [4, 3, 1, 2, 0], [1, 0, 2], [2, 1, 0], [0]]).length = 1 := by decide +kernel

private theorem large_words_length :
    (wordsEnum [6, 5, 5, 3, 3, 1]).length = 32 := by
  rewrite [wordsEnum, large_suffix_5]
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append,
      large_row_6_block_1, large_row_6_block_2, large_row_6_block_3, large_row_6_block_4, large_row_6_block_5,
      large_row_6_block_6, large_row_6_block_7, large_row_6_block_8, large_row_6_block_9, large_row_6_block_10,
      large_row_6_block_11, large_row_6_block_12, large_row_6_block_13, large_row_6_block_14, large_row_6_block_15,
      large_row_6_block_16, large_row_6_block_17, large_row_6_block_18, large_row_6_block_19, large_row_6_block_20,
      large_row_6_block_21, large_row_6_block_22, large_row_6_block_23, large_row_6_block_24, large_row_6_block_25,
      large_row_6_block_26, large_row_6_block_27, large_row_6_block_28, large_row_6_block_29, large_row_6_block_30,
      large_row_6_block_31, large_row_6_block_32, List.length_nil, Nat.reduceAdd]

private theorem words_count_large : (wordsEnum largeLatinShape).toFinset.card = 32 := by
  rw [List.toFinset_card_of_nodup (wordsEnum_nodup _)]
  exact large_words_length

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let i : Fin largeLatinShape.length := ⟨4, by decide⟩
  have bad := h largeLatinShape smallLatinShape largeLatinShape_wide smallLatinShape_wide rfl
    i (by decide) (by decide) (by decide)
  rw [wordCount_correct, wordCount_correct, words_count_small, words_count_large] at bad
  omega
