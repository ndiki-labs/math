module
import all C13CliqueEar
import all C13PathsOnDisjointSets
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Two disjoint three-edge ears at a
clique of order ten force an exact thirteen-cycle if their ends have
four choices of clique anchor each. -/
namespace Erdos556External.C13CliqueTenShortEars

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

private def one {n : Nat} {H : RamseyC9.Graph n} {x y : Fin n} (edge : H.Adj x y) :
    On H 1 x y ({x,y} : Set (Fin n)) := by
  refine ⟨RamseyC9.Graph.SimplePath.one edge,?_⟩
  intro i
  fin_cases i
  · rw [(RamseyC9.Graph.SimplePath.one edge).first]
    simp
  change (RamseyC9.Graph.SimplePath.one edge).vertex (Fin.last 1)∈({x,y} : Set (Fin n))
  rw [(RamseyC9.Graph.SimplePath.one edge).last]
  simp

private theorem choose {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n) (x : Fin n)
    (many : 4≤(attachments G f x).card) (S : Finset (Fin 10)) (small : S.card≤3) :
    ∃ a ∈ attachments G f x,a∉S :=
  Finset.exists_mem_notMem_of_card_lt_card (by omega : S.card<(attachments G f x).card)

theorem closes {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    {x y z w : Fin n} (xy : (relation G).Adj x y) (zw : (relation G).Adj z w)
    (apart : Disjoint ({x,y} : Set (Fin n)) ({z,w} : Set (Fin n)))
    (outside : ∀ v∈({x,y}∪{z,w} : Set (Fin n)),v∉Set.range f)
    (xp : 4≤(attachments G f x).card) (yp : 4≤(attachments G f y).card)
    (zp : 4≤(attachments G f z).card) (wp : 4≤(attachments G f w).card) :
    G.ContainsCycle 13 := by
  classical
  obtain ⟨a,ax,_⟩ := choose G f x xp ∅ (by decide)
  obtain ⟨b,by_,ba⟩ := choose G f y yp {a} (by simp)
  obtain ⟨c,cz,cFree⟩ := choose G f z zp {a,b} (by
    exact (Finset.card_insert_le _ _).trans (by simp))
  obtain ⟨d,dw,dFree⟩ := choose G f w wp {a,b,c} (by
    have h := Finset.card_insert_le b ({c} : Finset (Fin 10))
    exact (Finset.card_insert_le _ _).trans (by simp at h;omega))
  have ab : a≠b := (by simpa using ba : b≠a).symm
  have ⟨ca,cb⟩ : c≠a ∧ c≠b := by simpa using cFree
  have ⟨da,db,dc⟩ : d≠a ∧ d≠b ∧ d≠c := by simpa using dFree
  let H := relation G
  let M : Set (Fin n) := {f b,f c}
  let A : Set (Fin n) := {x,y}
  let B : Set (Fin n) := {z,w}
  have leftClean : Disjoint A M := Set.disjoint_left.mpr (by
    intro v va vm
    have hidden := outside v (Or.inl va)
    rcases vm with e|e
    · exact hidden ⟨b,e.symm⟩
    exact hidden ⟨c,e.symm⟩)
  have rightClean : Disjoint M B := Set.disjoint_left.mpr (by
    intro v vm vb
    have hidden := outside v (Or.inr vb)
    rcases vm with e|e
    · exact hidden ⟨b,e.symm⟩
    exact hidden ⟨c,e.symm⟩)
  let segment : On H 1 (f b) (f c) M := one (clique b c cb.symm)
  let returns := connect (connect (one xy) segment leftClean (attached by_)) (one zw)
    (Set.disjoint_union_left.mpr ⟨apart,rightClean⟩) (H.symmetric (attached cz))
  let U := (Finset.univ : Finset (Fin 10)) \ {b,c}
  have aIn : a∈U := by simp [U,ab,ca.symm]
  have dIn : d∈U := by simp [U,db,dc]
  have size : U.card=8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_insert_of_notMem (by simpa using cb.symm),Finset.card_singleton]
  let labels : Fin U.card ≃ ↥U := U.equivFin.symm
  let image (i : Fin U.card) := f (labels i).val
  have once : Function.Injective image := fun i j eq=>labels.injective (Subtype.ext (f.injective eq))
  have clique' (i j : Fin U.card) (ne : i≠j) : H.Adj (image i) (image j) :=
    clique _ _ (fun eq=>ne (labels.injective (Subtype.ext eq)))
  let ai := labels.symm ⟨a,aIn⟩
  let di := labels.symm ⟨d,dIn⟩
  have ea : image ai=f a := by simp [image,ai]
  have ed : image di=f d := by simp [image,di]
  have ne : di≠ai := fun eq=>da (f.injective (ed.symm.trans ((congrArg image eq).trans ea)))
  obtain ⟨P,words⟩ := H.clique_paths (length:=6) image once clique' di ai ne (by decide) (by omega)
  have clear : Disjoint ((A∪M)∪B) (Set.range image) := by
    apply Set.disjoint_left.mpr
    intro v there img
    obtain ⟨j,rfl⟩ := img
    rcases there with old|bside
    · rcases old with aside|middle
      · exact outside _ (Or.inl aside) ⟨(labels j).val,rfl⟩
      have allowed := (Finset.mem_sdiff.mp (labels j).property).2
      apply allowed
      rcases middle with eq|eq
      · exact Finset.mem_insert.mpr (Or.inl (f.injective eq))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (f.injective eq)))
    exact outside _ (Or.inr bside) ⟨(labels j).val,rfl⟩
  let tail : On H 6 (f d) (f a) (Set.range image) :=
    ⟨P.reframe ed ea,fun i=>by obtain ⟨j,eq⟩ := words i;exact ⟨j,eq.symm⟩⟩
  exact C13PathsOnDisjointSets.closes G (connect returns tail clear (attached dw))
    (H.symmetric (attached ax))

#print axioms closes
end Erdos556External.C13CliqueTenShortEars
