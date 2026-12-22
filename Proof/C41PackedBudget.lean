module
import all C41PackedRoutes
import Mathlib.Data.Fintype.Sum

namespace Erdos556External.C41PackedBudget

open SimpleGraph Erdos556.OddWindows Finset
open scoped BigOperators Classical
universe u
set_option autoImplicit false

theorem before_end {V : Type u} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (simple : w.IsPath) (S : Finset V)
    (terminal : ∀ z,z∈w.support → z∈S → z=v) {i : Nat} (early : i<w.length) :
    w.getVert i∉S := by
  intro hit
  have same := terminal _ (w.getVert_mem_support i) hit
  have ends : w.getVert i=w.getVert w.length := same.trans w.getVert_length.symm
  have eq := simple.getVert_injOn (by change i≤w.length;omega)
    (by change w.length≤w.length;exact le_rfl) ends
  omega

theorem stayed {V : Type u} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (simple : w.IsPath) (B S : Finset V) (start : u∈B)
    (stable : ∀ x∈B,∀ y,G.Adj x y → y∉S → y∈B)
    (terminal : ∀ z,z∈w.support → z∈S → z=v) {i : Nat} (early : i<w.length) :
    w.getVert i∈B := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    exact stable _ (ih (by omega)) _ (w.adj_getVert_succ (by omega)) (before_end w simple S terminal early)

theorem balance {V : Type u} [Fintype V] {n : Nat} (positive : 0<n) (G : SimpleGraph V)
    (P : Path G.Adj (n+n)) (B S : Finset V) (inB : ∀ i,P.vertex i∈B)
    (stable : ∀ x∈B,∀ y,G.Adj x y → y∉S → y∈B)
    (b : Fin (n+n) ↪ V) (paths : ∀ i,G.Walk (P.vertex i) (b i))
    (valid : ∀ i,(paths i).IsPath ∧ (∀ j,P.vertex j∈(paths i).support → j=i) ∧
      (∀ w,w∈(paths i).support → w∈S → w=b i))
    (apart : ∀ i j,i≠j → ∀ w,w∈(paths i).support → w∉(paths j).support) :
    ∃ i : Fin n,(paths (Fin.castAdd n i)).length-1+((paths (Fin.natAdd n i)).length-1)
      ≤ (B.card-(n+n))/n := by
  classical
  let L := fun i : Fin n => (paths (Fin.castAdd n i)).length-1
  let R := fun i : Fin n => (paths (Fin.natAdd n i)).length-1
  let Extra := Σ i : Fin n, Fin (L i) ⊕ Fin (R i)
  let pset := univ.image P.vertex
  have psubset : pset⊆B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact inB i
  have psize : pset.card=n+n := by simp [pset,Finset.card_image_of_injective _ P.injective]
  let encode (tag : Extra) : Σ i : Fin (n+n), Fin ((paths i).length-1) :=
    match tag with
    | ⟨i,Sum.inl j⟩ => ⟨Fin.castAdd n i,j⟩
    | ⟨i,Sum.inr j⟩ => ⟨Fin.natAdd n i,j⟩
  have injective : Function.Injective encode := by
    rintro ⟨i,l|r⟩ ⟨j,s|t⟩ same
    · have values := congrArg (fun z => z.1.val) same
      change i.val=j.val at values
      have ij : i=j := Fin.ext values
      subst j
      have digits := congrArg (fun z => z.2.val) same
      have sameTail : l=s := Fin.ext digits
      cases sameTail
      rfl
    · have values := congrArg (fun z => z.1.val) same
      change i.val=n+j.val at values
      exact (by omega : False).elim
    · have values := congrArg (fun z => z.1.val) same
      change n+i.val=j.val at values
      exact (by omega : False).elim
    have values := congrArg (fun z => z.1.val) same
    change n+i.val=n+j.val at values
    have ij : i=j := Fin.ext (by omega)
    subst j
    have digits := congrArg (fun z => z.2.val) same
    have sameTail : r=t := Fin.ext digits
    cases sameTail
    rfl
  let J := Σ i : Fin (n+n), Fin ((paths i).length-1)
  let W := B\pset
  let g : J → W := fun tag => by
    let i := tag.1
    let j := tag.2.val+1
    have earlier : j<(paths i).length := by have := tag.2.isLt; dsimp [j,i]; omega
    refine ⟨(paths i).getVert j,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
    · exact stayed (paths i) (valid i).1 B S (inB i) stable (valid i).2.2 earlier
    intro old
    obtain ⟨i',_,eq⟩ := Finset.mem_image.mp old
    have same : i'=i := (valid i).2.1 i' (eq.symm ▸ (paths i).getVert_mem_support j)
    subst i'
    have starts : (paths i).getVert 0=(paths i).getVert j := (paths i).getVert_zero.trans eq
    have no := (valid i).1.getVert_injOn (by change 0≤_;omega)
      (by change j≤_;omega) starts
    omega
  have distinct : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ same
    have equal := congrArg Subtype.val same
    change (paths i).getVert (a.val+1)=(paths j).getVert (b.val+1) at equal
    by_cases equalI : i=j
    · subst j
      have equalV := (valid i).1.getVert_injOn (by change a.val+1≤_;have:=a.isLt;omega)
        (by change b.val+1≤_;have:=b.isLt;omega) equal
      have equalT : a=b := Fin.ext (by omega)
      cases equalT
      rfl
    exact (apart i j equalI _ ((paths i).getVert_mem_support _) (equal.symm ▸ (paths j).getVert_mem_support _)).elim
  have enough := Fintype.card_le_of_injective (g ∘ encode) (distinct.comp injective)
  have paid : (∑ i, (L i+R i))≤B.card-(n+n) := by
    have weighted : Fintype.card Extra=∑ i, (L i+R i) := by simp [Extra,Fintype.card_sigma]
    have remaining : Fintype.card W=B.card-(n+n) := by
      rw [Fintype.card_coe,show W=B\pset from rfl,Finset.card_sdiff_of_subset psubset,psize]
    exact weighted ▸ remaining ▸ enough
  exact C41PackedRoutes.choose_pair positive L R paid

#print axioms balance
end Erdos556External.C41PackedBudget
