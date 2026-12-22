module
public meta import Lean.PrivateName
import all Odd28TriangleOutside7
import all Erdos556External.EndpointFourFan
import Lean

/-! Christian Hissibini, private. The short-path reduction at surplus 14. -/

namespace Erdos556External.Odd27TriangleEndpointFourFan9
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside outsideContacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "odd73EndpointFourFanFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.EndpointFourFan name.getId))

theorem short_four {V:Type u} [Fintype V] {p δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+9 ≤ 4*δ) (stock : p+7≤2*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P:Path G.Adj (p+1)) (absent:¬Extends P)
    (x y:Outside P) (different:x≠y) (w:Fin 4 → Outside P)
    (injective:Function.Injective w)
    (firstEdges:∀r,G.Adj x.val (w r).val) (lastEdges:∀r,G.Adj y.val (w r).val):
    ∃R:Path G.Adj 5,R.vertex 0=x.val ∧ R.vertex 4=y.val ∧
      ∀i j,P.vertex i≠R.vertex j := by
  classical
  have xy:x.val≠y.val:=fun same=>different (Subtype.ext same)
  have xw (r):x.val≠(w r).val:=G.ne_of_adj (firstEdges r)
  have yw (r):y.val≠(w r).val:=G.ne_of_adj (lastEdges r)
  let E:Path G.Adj 3:=Erdos556.IndexedPaths.ofList [x.val,(w 0).val,y.val]
    ⟨by simp [List.nodup_cons,xy,xw,yw,Ne.symm (yw 0)],
      .cons (firstEdges 0) (.cons (lastEdges 0).symm (.single _))⟩ rfl
  have eApart:∀i j,P.vertex i≠E.vertex j := by
    intro i j
    have cases:j.val=0 ∨ j.val=1 ∨ j.val=2:=by have h:=j.isLt;omega
    rcases cases with h|h|h
    · simpa [E,Erdos556.IndexedPaths.ofList,h] using x.property i
    · simpa [E,Erdos556.IndexedPaths.ofList,h] using (w 0).property i
    · simpa [E,Erdos556.IndexedPaths.ofList,h] using y.property i
  let T:=liftOutside P E eApart
  let Z:=Exterior P E eApart
  let CP:Fin 4 → Nat:=fun r=>contacts P (w r).val
  let CQ:Fin 4 → Nat:=fun r=>contacts E (w r).val
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts T (w r)
  by_contra noFour
  have disjoint (a b:Fin 4) (ab:a≠b) (z:Z):
      ¬(G.Adj (w a).val z.val.val ∧ G.Adj (w b).val z.val.val) := by
    intro common
    have wz (r) (h:G.Adj (w r).val z.val.val):(w r).val≠z.val.val:=G.ne_of_adj h
    have wa:(w a).val≠(w b).val:=fun same=>ab (injective (Subtype.ext same))
    have xz:x.val≠z.val.val:=by
      intro same
      apply z.property (0:Fin 3)
      exact Subtype.ext same
    have yz:y.val≠z.val.val:=by
      intro same
      apply z.property (2:Fin 3)
      exact Subtype.ext same
    let D:Path G.Adj 5:=Erdos556.IndexedPaths.ofList [x.val,(w a).val,z.val.val,(w b).val,y.val]
      ⟨by simp [List.nodup_cons,xy,xw,yw,Ne.symm (yw a),Ne.symm (yw b),
          wa,wz a common.1,Ne.symm (wz b common.2),xz,Ne.symm yz],
       .cons (firstEdges a) (.cons common.1 (.cons common.2.symm (.cons (lastEdges b).symm (.single _))))⟩ rfl
    apply noFour
    refine ⟨D,rfl,rfl,?_⟩
    intro i j
    have cases:j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4:=by have h:=j.isLt;omega
    rcases cases with h|h|h|h|h
    · simpa [D,Erdos556.IndexedPaths.ofList,h] using x.property i
    · simpa [D,Erdos556.IndexedPaths.ofList,h] using (w a).property i
    · simpa [D,Erdos556.IndexedPaths.ofList,h] using z.val.property i
    · simpa [D,Erdos556.IndexedPaths.ofList,h] using (w b).property i
    · simpa [D,Erdos556.IndexedPaths.ofList,h] using y.property i
  have pPair (a b:Fin 4) (ab:a≠b):2*(CP a+CP b) < p+6 := by
    by_contra large
    exact absent (CommonNeighborExtension.extend_through_common (fun _ _ h=>h.symm)
      (fun _ h=>G.irrefl h) P (w a).val (w b).val x.val
      (fun same=>ab (injective (Subtype.ext same))) (w a).property (w b).property x.property
      (firstEdges a).symm (firstEdges b) (by change p+6 ≤ 2*(CP a+CP b);omega))
  have pBound:(∑r:Fin 4,CP r) ≤ p+5 := by
    have h01:=pPair 0 1 (by decide)
    have h23:=pPair 2 3 (by decide)
    rw [(odd73EndpointFourFanFact% Erdos556External.EndpointFourFan.sum_four)]
    omega
  have qEach (r : Fin 4) : CQ r≤2 := by
    classical
    let S := (Finset.univ : Finset (Fin 3)).filter (fun j=>G.Adj (w r).val (E.vertex j))
    have miss : ¬G.Adj (w r).val (E.vertex 1) := by
      change ¬G.Adj (w r).val (w 0).val
      exact triangleFree x.val (w r).val (w 0).val (firstEdges r) (firstEdges 0)
    have subset : S⊆(Finset.univ : Finset (Fin 3)).erase 1 := by
      intro i hi
      have e := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨fun eq=>miss (eq ▸ e),Finset.mem_univ _⟩
    have cap := Finset.card_le_card subset
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at cap
    exact (Fintype.card_subtype _).trans_le cap
  let bank : Finset Z := Finset.univ.filter (fun z=>G.Adj x.val z.val.val)
  have enough : 1≤bank.card := by
    have boundP := BicycleLengthBound.contacts_sparse G P absent x.val x.property
    have boundE := Odd33TriangleDouble9.charge_one G E x.val triangleFree
    have physical := ShortWindowDetours.two_path_degree_split G P E eApart x
    have exactCount := ShortWindowDetours.exterior_contacts G P E eApart x
    change outsideContacts T x=Nat.card {z : Z // G.Adj x.val z.val.val} at exactCount
    rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype bank (fun _=>by simp [bank])] at exactCount
    change TwoPathExtension.degree G.Adj x.val=contacts P x.val+contacts E x.val+outsideContacts T x at physical
    have lower := minimum x.val
    omega
  have zBound:(∑r:Fin 4,CZ r)+1 ≤ Fintype.card Z := by
    let D:=Σr:Fin 4,{z:Z // G.Adj (w r).val z.val.val}
    let f:D ⊕ ↥bank → Z:=Sum.elim (fun z=>z.2.val) Subtype.val
    have notBank (r : Fin 4) (z : ↥bank) : ¬G.Adj (w r).val z.val.val.val :=
      triangleFree x.val (w r).val z.val.val.val (firstEdges r) (Finset.mem_filter.mp z.property).2
    have inj:Function.Injective f := by
      rintro (⟨a,u⟩|i) (⟨b,v⟩|j) same
      · change u.val=v.val at same
        by_cases equal:a=b
        · subst b
          have eq:u=v:=Subtype.ext same
          cases eq
          rfl
        exact False.elim (disjoint a b equal u.val ⟨u.property,by rw [same];exact v.property⟩)
      · have eq : u.val=j.val := same
        exact False.elim (notBank a j (eq ▸ u.property))
      · have eq : v.val=i.val := same.symm
        exact False.elim (notBank b i (eq ▸ v.property))
      exact congrArg Sum.inr (Subtype.ext same)
    have bound:=Fintype.card_le_of_injective f inj
    have physical (r:Fin 4):CZ r=Fintype.card {z:Z // G.Adj (w r).val z.val.val}:=
      (ShortWindowDetours.exterior_contacts G P E eApart (w r)).trans Nat.card_eq_fintype_card
    rw [(odd73EndpointFourFanFact% Erdos556External.EndpointFourFan.sum_four),
      physical 0,physical 1,physical 2,physical 3]
    have paid : Fintype.card {z:Z // G.Adj (w 0).val z.val.val}+
        Fintype.card {z:Z // G.Adj (w 1).val z.val.val}+
        Fintype.card {z:Z // G.Adj (w 2).val z.val.val}+
        Fintype.card {z:Z // G.Adj (w 3).val z.val.val}+bank.card≤Fintype.card Z := by
      simpa only [D,Z,Fintype.card_sum,Fintype.card_coe,Fintype.card_sigma,
        (odd73EndpointFourFanFact% Erdos556External.EndpointFourFan.sum_four)] using bound
    omega
  have split (r:Fin 4):δ ≤ CP r+CQ r+CZ r := by
    have lower:=minimum (w r).val
    have equality:=ShortWindowDetours.two_path_degree_split G P E eApart (w r)
    change TwoPathExtension.degree G.Adj (w r).val=CP r+CQ r+CZ r at equality
    omega
  have h0:=split 0
  have h1:=split 1
  have h2:=split 2
  have h3:=split 3
  have q0:=qEach 0
  have q1:=qEach 1
  have q2:=qEach 2
  have q3:=qEach 3
  have physicalOrder:Fintype.card V=p+4+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside T
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=3+Nat.card Z at second
    omega
  rw [(odd73EndpointFourFanFact% Erdos556External.EndpointFourFan.sum_four)] at pBound zBound
  omega

#print axioms short_four

end Erdos556External.Odd27TriangleEndpointFourFan9
