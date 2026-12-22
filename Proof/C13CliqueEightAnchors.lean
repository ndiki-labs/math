module
import all C13CliqueNineShortBudget
import Mathlib.Combinatorics.Hall.Finite

/-! Christian Hissibini, private. Five heavily attached vertices at
an eight-clique recruit six anchors for an actual alternating C13. -/
namespace Erdos556External.C13CliqueEightAnchors

open RamseyC12 C12CliqueExteriorPaths
set_option autoImplicit false
set_option maxRecDepth 16384

private def extend {s n : Nat} (f : Fin s ↪ Fin n) (x : Fin n) (fresh : x∉Set.range f) :
    Fin (s+1) ↪ Fin n :=
  ⟨Fin.lastCases x f,by
    intro a b eq
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at eq
        exact (fresh ⟨b,eq.symm⟩).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at eq
        exact (fresh ⟨a,eq⟩).elim
      | cast b =>
        simp only [Fin.lastCases_castSucc] at eq
        exact congrArg Fin.castSucc (f.injective eq)⟩

private theorem extend_old {s n : Nat} (f : Fin s ↪ Fin n) (x : Fin n) (fresh) (i : Fin s) :
    extend f x fresh i.castSucc=f i := by
  change Fin.lastCases x (⇑f) i.castSucc=f i
  exact Fin.lastCases_castSucc i

private theorem extend_last {s n : Nat} (f : Fin s ↪ Fin n) (x : Fin n) (fresh) :
    extend f x fresh (Fin.last s)=x := by
  change Fin.lastCases x (⇑f) (Fin.last s)=x
  rw [Fin.lastCases_last]

private theorem label_away {s n : Nat} (D : Finset (Fin n)) (f : Fin s ↪ Fin n)
    (many : s<D.card) : ∃ x∈D,x∉Set.range f := by
  classical
  have large : (Finset.univ.map f).card<D.card := by simpa using many
  obtain ⟨z,mem,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card large
  exact ⟨z,mem,by simpa [Set.mem_range] using fresh⟩

private def word : Fin 13 → Fin 8 ⊕ Fin 5 :=
  ![.inl 4,.inr 0,.inl 0,.inr 1,.inl 1,.inr 2,.inl 2,.inr 3,.inl 3,.inr 4,
     .inl 5,.inl 6,.inl 7]

private def valid (i : Fin 5) (j : Fin 8) : Prop :=
  (j.val < 4 ∧ (i.val=j.val ∨ i.val=j.val+1)) ∨ (i=0 ∧ j=4) ∨ (i=4 ∧ j=5)

private instance (i : Fin 5) (j : Fin 8) : Decidable (valid i j) := by
  unfold valid
  infer_instance

private theorem word_injective : Function.Injective word := by decide +kernel

private theorem word_edges : ∀ i : Fin 13,
    (∃ a b : Fin 8,a≠b ∧ word i=.inl a ∧ word (Erdos556.next i)=.inl b) ∨
    (∃ a : Fin 5,∃ b : Fin 8,valid a b ∧
      ((word i=.inr a ∧ word (Erdos556.next i)=.inl b) ∨
       (word i=.inl b ∧ word (Erdos556.next i)=.inr a))) := by decide +kernel

theorem closes {n : Nat} (G : Graph n) (f : Fin 8 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (x : Fin 5 ↪ Fin n) (outside : ∀ i,x i∉Set.range f)
    (many : ∀ i,6≤(attachments G f (x i)).card) : G.ContainsCycle 13 := by
  classical
  let A (i : Fin 5) := attachments G f (x i)
  let family (i : Fin 4) := A i.castSucc ∩ A i.succ
  have meet (i : Fin 4) : 4≤(family i).card := by
    have left := many i.castSucc
    have right := many i.succ
    have count := Finset.card_union_add_card_inter (A i.castSucc) (A i.succ)
    have stock := Finset.card_le_univ (A i.castSucc∪A i.succ)
    rw [Fintype.card_fin] at stock
    change 6≤(A i.castSucc).card at left
    change 6≤(A i.succ).card at right
    change 4≤(A i.castSucc ∩ A i.succ).card
    omega
  have hall (Q : Finset (Fin 4)) : Q.card≤(Q.biUnion family).card := by
    by_cases empty : Q=∅
    · simp [empty]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have room : Q.card≤4 := by simpa using Finset.card_le_univ Q
    exact room.trans ((meet i).trans
      (Finset.card_le_card (fun j hj=>Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)))
  obtain ⟨e,one,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' family).mp hall
  let e4 : Fin 4 ↪ Fin 8 := ⟨e,one⟩
  obtain ⟨a,aA,aFresh⟩ := label_away (A 0) e4 (by have := many 0;change 6≤(A 0).card at this;omega)
  let e5 := extend e4 a aFresh
  obtain ⟨b,bA,bFresh⟩ := label_away (A 4) e5 (by have := many 4;change 6≤(A 4).card at this;omega)
  let e6 := extend e5 b bFresh
  obtain ⟨c,_,cFresh⟩ := label_away Finset.univ e6 (by simp)
  let e7 := extend e6 c cFresh
  obtain ⟨d,_,dFresh⟩ := label_away Finset.univ e7 (by simp)
  let e8 := extend e7 d dFresh
  have old (j : Fin 4) : e8 j.castSucc.castSucc.castSucc.castSucc=e j := by
    simp only [e8,e7,e6,e5,extend_old,e4,Function.Embedding.coeFn_mk]
  have leftAnchor : e8 4=a := by
    change e8 (Fin.last 4).castSucc.castSucc.castSucc=a
    simp only [e8,e7,e6,e5,extend_old,extend_last]
  have rightAnchor : e8 5=b := by
    change e8 (Fin.last 5).castSucc.castSucc=b
    simp only [e8,e7,e6,extend_old,extend_last]
  have actual (i : Fin 5) (j : Fin 8) (h : valid i j) : G.adj (x i) (f (e8 j))=true := by
    rcases h with ⟨room,adjacent⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · let index : Fin 4 := ⟨j.val,room⟩
      have eq : index.castSucc.castSucc.castSucc.castSucc=j := Fin.ext rfl
      have contact := Finset.mem_inter.mp (hit index)
      rw [←eq,old]
      rcases adjacent with p|p
      · have rel : i=index.castSucc := Fin.ext p
        rw [rel]
        exact attached contact.1
      have rel : i=index.succ := Fin.ext p
      rw [rel]
      exact attached contact.2
    · rw [leftAnchor]
      exact attached aA
    rw [rightAnchor]
    exact attached bA
  let map : Fin 8 ⊕ Fin 5 → Fin n := Sum.elim (f∘e8) x
  have sep : Function.Injective map := by
    intro u v eq
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (e8.injective (f.injective eq))
      | inr j => exact (outside j ⟨e8 a,eq⟩).elim
    | inr i =>
      cases v with
      | inl b => exact (outside i ⟨e8 b,eq.symm⟩).elim
      | inr j => exact congrArg Sum.inr (x.injective eq)
  refine ⟨map∘word,sep.comp word_injective,?_⟩
  intro i j next
  have atJ : Erdos556.next i=j := Fin.ext next.symm
  subst j
  change G.adj (map (word i)) (map (word (Erdos556.next i)))=true
  rcases word_edges i with ⟨a,b,ne,here,there⟩|⟨a,b,allowed,⟨here,there⟩|⟨here,there⟩⟩
  · rw [here,there]
    exact clique _ _ (fun eq=>ne (e8.injective eq))
  · rw [here,there]
    exact actual a b allowed
  rw [here,there]
  exact (G.symm _ _).trans (actual a b allowed)

theorem att_cap {n : Nat} (G : Graph n) (f : Fin 8 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noNine : ¬∃ g : Fin 9 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    {x : Fin n} (outside : x∉Set.range f) : (attachments G f x).card≤7 := by
  classical
  by_contra! all
  have size : (attachments G f x).card=Fintype.card (Fin 8) := by
    have h := Finset.card_le_univ (attachments G f x)
    rw [Fintype.card_fin] at h ⊢
    omega
  have full := Finset.eq_univ_of_card _ size
  have adjacent (i : Fin 8) : G.adj x (f i)=true := attached (by rw [full];exact Finset.mem_univ _)
  let g := extend f x outside
  apply noNine
  refine ⟨g,?_⟩
  intro a b ne
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (ne rfl).elim
    | cast b => simp only [g,extend_last,extend_old];exact adjacent b
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp only [g,extend_last,extend_old];exact (G.symm _ _).trans (adjacent a)
    | cast b =>
      simp only [g,extend_old]
      exact clique a b (fun eq=>ne (congrArg Fin.castSucc eq))

#print axioms closes
#print axioms att_cap
end Erdos556External.C13CliqueEightAnchors
