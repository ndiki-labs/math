module
public meta import Lean.PrivateName
import all C28FirstPathChords
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos556External.C28OddFanEquality
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c28OddFanFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

theorem fan_cap {V : Type u} [Fintype V] {δ p fan : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) (minimum : ∀ v,δ≤degree G.Adj v)
    (positive : (p+2)/2<δ) (odd : (fan+1)%2=1)
    (counted : Fintype.card V-(p+1)≤(fan+1)*(δ-(p+2)/2))
    (i j : Fin (p+1)) (gap : j.val=i.val+2) :
    Fintype.card {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}≤fan := by
  classical
  let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
  let map (a : Σ x : Fan,{z : Outside P // G.Adj x.val.val z.val}) : Outside P := a.2.val
  have once : Function.Injective map := by
    rintro ⟨x,z⟩ ⟨y,w⟩ eq
    have zw : z.val=w.val := eq
    have xy : x=y := by
      by_contra ne
      have dz : x.val.val≠z.val.val := fun eq=>G.irrefl (show G.Adj z.val.val z.val.val by simpa only [eq] using z.property)
      have dw : y.val.val≠z.val.val := by
        intro eq
        have same : y.val.val=w.val.val := eq.trans (congrArg Subtype.val zw)
        exact G.irrefl (show G.Adj w.val.val w.val.val by simpa only [same] using w.property)
      have dy : x.val.val≠y.val.val := fun eq=>ne (Subtype.ext (Subtype.ext eq))
      have sep : P.vertex i≠P.vertex j := fun eq=>by
        have values := congrArg Fin.val (P.injective eq)
        omega
      apply absent
      refine (c28OddFanFromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
        (by omega) (by change j.val < i.val+4;omega) (by change i.val+4 ≤ j.val+2;omega)
        ?_ rfl rfl rfl ?_
      · refine ⟨?_,.cons x.property.1 (.cons z.property (.cons ?_ (.cons y.property.2.symm (.single _))))⟩
        · simp [List.nodup_cons,sep,dz,dw.symm,dy,x.val.property,y.val.property,z.val.property,
            fun k=>(x.val.property k).symm,fun k=>(y.val.property k).symm,fun k=>(z.val.property k).symm]
        rw [zw]
        exact w.property.symm
      intro v mem firstNe lastNe k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · exact (firstNe rfl).elim
      · exact x.val.property k
      · exact z.val.property k
      · exact y.val.property k
      exact (lastNe rfl).elim
    subst y
    exact congrArg (Sigma.mk x) (Subtype.ext zw)
  have count := Fintype.card_le_of_injective map once
  have countSigma := count
  rw [Fintype.card_sigma] at count
  have per (x : Fan) : δ-(p+2)/2≤Fintype.card {z : Outside P // G.Adj x.val.val z.val} := by
    have total := degree_split P x.val.val
    have inside := BicycleLengthBound.contacts_sparse G P absent x.val.val x.val.property
    have lower := minimum x.val.val
    change δ-(p+2)/2≤outsideContacts P x.val.val
    omega
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Fan)) (fun x _=>per x)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
  change Fintype.card Fan≤fan
  by_contra! large
  have low : (fan+1)*(δ-(p+2)/2)≤Fintype.card Fan*(δ-(p+2)/2) := Nat.mul_le_mul_right _ (by omega)
  have order := card_outside P
  have naturalBound : Fintype.card V-(p+1)=Fintype.card (Outside P) := by omega
  have capEquality : Fintype.card Fan*(δ-(p+2)/2)=(fan+1)*(δ-(p+2)/2) := by omega
  have fanSize : Fintype.card Fan=fan+1 := Nat.eq_of_mul_eq_mul_right (by omega) capEquality
  have fibers : Fintype.card (Σ x : Fan,{z : Outside P // G.Adj x.val.val z.val})=Fintype.card (Outside P) := by
    rw [Fintype.card_sigma]
    omega
  have onto := ((Fintype.bijective_iff_injective_and_card map).mpr ⟨once,fibers⟩).2
  let core : SimpleGraph Fan := G.comap (fun x=>x.val.val)
  have degreeOne (a : Fan) : core.degree a=1 := by
    obtain ⟨⟨w,t⟩,equal⟩ := onto a.val
    have atA : t.val=a.val := equal
    have edge : core.Adj a w := by
      change G.Adj a.val.val w.val.val
      exact (atA ▸ t.property).symm
    rw [←SimpleGraph.card_neighborSet_eq_degree]
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨w,edge⟩,?_⟩
    intro v
    have connects : G.Adj v.val.val.val a.val.val := v.property.symm
    let fromV : Σ x : Fan,{z : Outside P // G.Adj x.val.val z.val} := ⟨v.val,⟨a.val,connects⟩⟩
    have eq : fromV=⟨w,t⟩ := once equal.symm
    exact Subtype.ext (congrArg Sigma.fst eq)
  have hand : fan+1=2*core.edgeFinset.card := by
    calc
      fan+1=Fintype.card Fan := fanSize.symm
      _=∑ v,core.degree v := by simp [degreeOne]
      _=2*core.edgeFinset.card := core.sum_degrees_eq_twice_card_edges
  omega

#print axioms fan_cap
end Erdos556External.C28OddFanEquality
