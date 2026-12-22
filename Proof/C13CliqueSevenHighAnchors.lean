module
public meta import Lean.PrivateName
import all C13CliqueEightAnchors

/-! Christian Hissibini, private. Six high vertices of a seven-clique
must all carry the same six anchors. -/
namespace Erdos556External.C13CliqueSevenHighAnchors

open RamseyC12 C12CliqueExteriorPaths
set_option autoImplicit false
set_option maxRecDepth 16384

macro "appendAnchor%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueEightAnchors
    `Erdos556External.C13CliqueEightAnchors.extend))

macro "anchorOld%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueEightAnchors
    `Erdos556External.C13CliqueEightAnchors.extend_old))

macro "anchorLast%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueEightAnchors
    `Erdos556External.C13CliqueEightAnchors.extend_last))

private def word : Fin 13→Fin 7 ⊕ Fin 6 :=
  ![.inl 0,.inr 0,.inl 1,.inr 1,.inl 2,.inr 2,.inl 3,.inr 3,.inl 4,.inr 4,.inl 5,.inr 5,.inl 6]

private theorem word_one : Function.Injective word := by decide +kernel

private theorem word_edges : ∀ i : Fin 13,
    (∃ a b : Fin 7,a≠b ∧ word i=.inl a ∧ word (Erdos556.next i)=.inl b) ∨
    (∃ j : Fin 6,word i=.inl j.castSucc ∧ word (Erdos556.next i)=.inr j) ∨
    (∃ j : Fin 6,word i=.inr j ∧ word (Erdos556.next i)=.inl j.succ) := by decide +kernel

private theorem hall {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n) (x : Fin 6 ↪ Fin n)
    (high : ∀ i,(attachments G f (x i)).card=6)
    (different : attachments G f (x 0)≠attachments G f (x 5)) :
    ∃ e : Fin 7 ↪ Fin 7,∀ i : Fin 6,
      e i.castSucc∈attachments G f (x i) ∧ e i.succ∈attachments G f (x i) := by
  classical
  let A (i : Fin 6) := attachments G f (x i)
  let inner (i : Fin 5) := A i.castSucc∩A i.succ
  let F : Fin 7→Finset (Fin 7) := Fin.lastCases (A 5) (Fin.cases (A 0) inner)
  have first : F 0=A 0 := by rfl
  have last : F 6=A 5 := by
    change Fin.lastCases (A 5) (Fin.cases (A 0) inner) (Fin.last 6)=A 5
    rw [Fin.lastCases_last]
  have middle (i : Fin 5) : F i.succ.castSucc=inner i := by
    change Fin.lastCases (A 5) (Fin.cases (A 0) inner) i.succ.castSucc=inner i
    rw [Fin.lastCases_castSucc,Fin.cases_succ]
  have atLeast (i : Fin 7) : 5≤(F i).card := by
    induction i using Fin.lastCases with
    | last => simpa [show Fin.last 6=(6:Fin 7) from rfl,last,A] using show 5≤(attachments G f (x 5)).card by rw [high];decide
    | cast j =>
      induction j using Fin.cases with
      | zero => rw [show (0 : Fin 6).castSucc=(0 : Fin 7) from rfl,first,show (A 0).card=6 from high 0];decide
      | succ i =>
        rw [middle]
        have a : (A i.castSucc).card=6 := high i.castSucc
        have b : (A i.succ).card=6 := high i.succ
        have counts := Finset.card_union_add_card_inter (A i.castSucc) (A i.succ)
        have room := Finset.card_le_univ (A i.castSucc∪A i.succ)
        rw [Fintype.card_fin] at room
        change 5≤(A i.castSucc∩A i.succ).card
        omega
  have conditions (S : Finset (Fin 7)) : S.card≤(S.biUnion F).card := by
    by_cases empty : S=∅
    · simp [empty]
    have included (i : Fin 7) (hit : i∈S) : F i⊆S.biUnion F :=
      fun _ hy=>Finset.mem_biUnion.mpr ⟨i,hit,hy⟩
    by_cases small : S.card≤5
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      exact small.trans ((atLeast i).trans (Finset.card_le_card (included i hi)))
    by_cases six : S.card≤6
    · have terminal : 0∈S ∨ 6∈S := by
        by_contra! missing
        have sub : S⊆Finset.univ.filter (fun i : Fin 7=>i≠0 ∧ i≠6) :=
          fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h=>missing.1 (h ▸ hi),fun h=>missing.2 (h ▸ hi)⟩
        have cap := Finset.card_le_card sub
        have numeric : (Finset.univ.filter (fun i : Fin 7=>i≠0 ∧ i≠6)).card=5 := by decide +kernel
        omega
      rcases terminal with h|h
      · have cap := Finset.card_le_card (included 0 h)
        rw [first,show (A 0).card=6 from high 0] at cap
        omega
      have cap := Finset.card_le_card (included 6 h)
      rw [last,show (A 5).card=6 from high 5] at cap
      omega
    have top := Finset.card_le_univ S
    rw [Fintype.card_fin] at top
    have all : S=Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];omega)
    have merged : A 0∪A 5⊆S.biUnion F := by
      rw [←first,←last]
      exact Finset.union_subset (included 0 (by rw [all];exact Finset.mem_univ _))
        (included 6 (by rw [all];exact Finset.mem_univ _))
    have distinctUnion : 7≤(A 0∪A 5).card := by
      by_contra! fewer
      have h₀ : (A 0).card=6 := high 0
      have h₅ : (A 5).card=6 := high 5
      have eq0 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : A 0⊆A 0∪A 5)
        (show (A 0∪A 5).card≤(A 0).card by omega)
      have eq5 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right : A 5⊆A 0∪A 5)
        (show (A 0∪A 5).card≤(A 5).card by omega)
      exact different (eq0.trans eq5.symm)
    exact top.trans (distinctUnion.trans (Finset.card_le_card merged))
  obtain ⟨e,one,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp conditions
  refine ⟨⟨e,one⟩,?_⟩
  intro i
  constructor
  · induction i using Fin.cases with
    | zero =>
      have h := hit 0
      rw [first] at h
      exact h
    | succ j =>
      have h := hit j.succ.castSucc
      rw [middle] at h
      exact (Finset.mem_inter.mp h).2
  induction i using Fin.lastCases with
  | last =>
    have h := hit 6
    rw [last] at h
    exact h
  | cast j =>
    have same : j.castSucc.succ=j.succ.castSucc := Fin.ext rfl
    rw [same]
    have h := hit j.succ.castSucc
    rw [middle] at h
    exact (Finset.mem_inter.mp h).1

theorem different_closes {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (x : Fin 6 ↪ Fin n) (outside : ∀ i,x i∉Set.range f)
    (high : ∀ i,(attachments G f (x i)).card=6)
    (different : attachments G f (x 0)≠attachments G f (x 5)) :
    G.ContainsCycle 13 := by
  obtain ⟨e,profile⟩ := hall G f x high different
  let map : Fin 7⊕Fin 6→Fin n := Sum.elim (f∘e) x
  have once : Function.Injective map := by
    intro u v same
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (e.injective (f.injective same))
      | inr i => exact (outside i ⟨e a,same⟩).elim
    | inr i =>
      cases v with
      | inl a => exact (outside i ⟨e a,same.symm⟩).elim
      | inr j => exact congrArg Sum.inr (x.injective same)
  refine ⟨map∘word,once.comp word_one,?_⟩
  intro i j next
  have eq : Erdos556.next i=j := Fin.ext next.symm
  subst j
  change G.adj (map (word i)) (map (word (Erdos556.next i)))=true
  rcases word_edges i with ⟨a,b,ne,left,right⟩|⟨k,left,right⟩|⟨k,left,right⟩
  · rw [left,right]
    exact clique _ _ (fun h=>ne (e.injective h))
  · rw [left,right]
    exact (G.symm _ _).trans (attached (profile k).1)
  rw [left,right]
  exact attached (profile k).2

theorem att_cap {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noEight : ¬∃ g : Fin 8 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    {x : Fin n} (outside : x∉Set.range f) : (attachments G f x).card≤6 := by
  classical
  by_contra! all
  have size : (attachments G f x).card=Fintype.card (Fin 7) := by
    have h := Finset.card_le_univ (attachments G f x)
    rw [Fintype.card_fin] at h ⊢
    omega
  have full := Finset.eq_univ_of_card _ size
  have adjacent (i : Fin 7) : G.adj x (f i)=true := attached (by rw [full];exact Finset.mem_univ _)
  let g := (appendAnchor%) f x outside
  apply noEight
  refine ⟨g,?_⟩
  intro a b ne
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (ne rfl).elim
    | cast b => simp only [g,anchorLast%,anchorOld%];exact adjacent b
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp only [g,anchorLast%,anchorOld%];exact (G.symm _ _).trans (adjacent a)
    | cast b =>
      simp only [g,anchorOld%]
      exact clique a b (fun eq=>ne (congrArg Fin.castSucc eq))

theorem choose_ends {n : Nat} (D : Finset (Fin n)) {x y : Fin n}
    (hx : x∈D) (hy : y∈D) (ne : x≠y) (large : 6≤D.card) :
    ∃ g : Fin 6 ↪ Fin n,g 0=y ∧ g 5=x ∧ ∀ i,g i∈D := by
  classical
  let S := (D.erase x).erase y
  have fits : 4≤S.card := by
    have yy : y∈D.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
    have h₀ := Finset.card_erase_add_one hx
    have h₁ := Finset.card_erase_add_one yy
    change S.card+1=(D.erase x).card at h₁
    omega
  obtain ⟨U,sub,eq⟩ := Finset.exists_subset_card_eq fits
  let e := (finCongr eq.symm).trans U.equivFin.symm
  let t : Fin 4 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ same=>e.injective (Subtype.ext same)⟩
  have inside (i : Fin 4) : t i∈S := sub (e i).property
  have awayX (i : Fin 4) : t i≠x :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (inside i)).2).1
  have awayY (i : Fin 4) : t i≠y := (Finset.mem_erase.mp (inside i)).1
  let z := (appendAnchor%) t y (fun ⟨i,h⟩=>awayY i h)
  have xFree : x∉Set.range z := by
    rintro ⟨i,eq⟩
    induction i using Fin.lastCases with
    | last => simp only [z,anchorLast%] at eq;exact ne eq.symm
    | cast j => simp only [z,anchorOld%] at eq;exact awayX j eq
  let g := (appendAnchor%) z x xFree
  let swap := Equiv.swap (0 : Fin 6) 4
  refine ⟨swap.toEmbedding.trans g,?_,?_,?_⟩
  · change g (swap 0)=y
    rw [show swap 0=4 by simp [swap]]
    change g (Fin.last 4).castSucc=y
    simp only [g,anchorOld%,z,anchorLast%]
  · change g (swap 5)=x
    rw [show swap 5=5 by decide]
    change g (Fin.last 5)=x
    simp only [g,anchorLast%]
  intro i
  change g (swap i)∈D
  generalize swap i=j
  induction j using Fin.lastCases with
  | last => simp only [g,anchorLast%];exact hx
  | cast j =>
    simp only [g,anchorOld%]
    induction j using Fin.lastCases with
    | last => simp only [z,anchorLast%];exact hy
    | cast j =>
      simp only [z,anchorOld%]
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (inside j))

noncomputable def highSet {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun x=>(attachments G f x).card=6)

theorem common {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n) (S : Finset (Fin n))
    (outside : ∀ x∈S,x∉Set.range f) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (avoid : ¬G.ContainsCycle 13) (large : 6≤(highSet G f S).card)
    {x y : Fin n} (hx : x∈highSet G f S) (hy : y∈highSet G f S) :
    attachments G f x=attachments G f y := by
  classical
  by_contra distinct
  have ne : x≠y := fun eq=>distinct (congrArg (attachments G f) eq)
  obtain ⟨g,e₀,e₅,coverage⟩ := choose_ends (highSet G f S) hx hy ne large
  have clean (i : Fin 6) := outside (g i) (Finset.mem_of_mem_filter _ (coverage i))
  have high (i : Fin 6) : (attachments G f (g i)).card=6 := (Finset.mem_filter.mp (coverage i)).2
  apply avoid (different_closes G f clique g clean high ?_)
  rw [e₀,e₅]
  exact Ne.symm distinct

#print axioms different_closes
#print axioms att_cap
#print axioms common
end Erdos556External.C13CliqueSevenHighAnchors
