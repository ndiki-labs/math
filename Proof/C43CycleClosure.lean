module
public meta import Lean.PrivateName
import all Erdos556External.DiracActualCycle
import all Erdos556External.HamiltonConnectedClosure

namespace Erdos556External.C43CycleClosure
open SimpleGraph Erdos556.OddWindows PathExtension
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u

macro "diracCycleFact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.DiracActualCycle
    `Erdos556External.DiracActualCycle.closed_order))

private theorem endpoint_chords {V : Type u} [Fintype V] {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (onto : Function.Surjective P.vertex)
    (dense : p+1≤TwoPathExtension.degree G.Adj (P.vertex ⟨0,by omega⟩)+
      TwoPathExtension.degree G.Adj (P.vertex ⟨p,by omega⟩)) :
    ∃ i : Fin p, G.Adj (P.vertex ⟨p,by omega⟩) (P.vertex i.castSucc) ∧
      G.Adj (P.vertex ⟨0,by omega⟩) (P.vertex i.succ) := by
  classical
  let x := P.vertex ⟨0,by omega⟩
  let y := P.vertex ⟨p,by omega⟩
  let A := {i : Fin p // G.Adj y (P.vertex i.castSucc)}
  let B := {i : Fin p // G.Adj x (P.vertex i.succ)}
  let f : A → {v // G.Adj y v} := fun i => ⟨P.vertex i.val.castSucc,i.property⟩
  let g : B → {v // G.Adj x v} := fun i => ⟨P.vertex i.val.succ,i.property⟩
  have fOne : Function.Injective f := by
    intro a b equal
    have indices := P.injective (congrArg Subtype.val equal)
    have values := congrArg (fun i : Fin (p+1) => i.val) indices
    exact Subtype.ext (Fin.ext values)
  have gOne : Function.Injective g := by
    intro a b equal
    have indices := P.injective (congrArg Subtype.val equal)
    have value := congrArg Fin.val indices
    exact Subtype.ext (Fin.ext (by change a.val.val+1=b.val.val+1 at value;omega))
  have fOnto : Function.Surjective f := by
    intro v
    obtain ⟨i,atI⟩ := onto v.val
    have before : i.val<p := by
      by_contra no
      have same : i=(⟨p,by omega⟩ : Fin (p+1)) := Fin.ext (by change i.val=p;have := i.isLt;omega)
      have endpoint : y=v.val := (congrArg P.vertex same.symm).trans atI
      have edge := v.property
      change G.Adj y v.val at edge
      rw [←endpoint] at edge
      exact G.irrefl edge
    let j : Fin p := ⟨i.val,before⟩
    have same : j.castSucc=i := Fin.ext rfl
    have endpoint : P.vertex j.castSucc=v.val := (congrArg P.vertex same).trans atI
    exact ⟨⟨j,endpoint.symm ▸ v.property⟩,Subtype.ext endpoint⟩
  have gOnto : Function.Surjective g := by
    intro v
    obtain ⟨i,atI⟩ := onto v.val
    have after : Nat.succ 0 ≤ i.val := by
      by_contra no
      have same : i=(⟨0,by omega⟩ : Fin (p+1)) := Fin.ext (by change i.val=0;omega)
      have endpoint : x=v.val := (congrArg P.vertex same.symm).trans atI
      have edge := v.property
      change G.Adj x v.val at edge
      rw [←endpoint] at edge
      exact G.irrefl edge
    let j : Fin p := ⟨i.val-1,by have := i.isLt;omega⟩
    have next : j.succ=i := Fin.ext (by change i.val-1+1=i.val;omega)
    have endpoint : P.vertex j.succ=v.val := (congrArg P.vertex next).trans atI
    exact ⟨⟨j,endpoint.symm ▸ v.property⟩,Subtype.ext endpoint⟩
  have first : Fintype.card A=TwoPathExtension.degree G.Adj y :=
    Fintype.card_congr (Equiv.ofBijective f ⟨fOne,fOnto⟩)
  have last : Fintype.card B=TwoPathExtension.degree G.Adj x :=
    Fintype.card_congr (Equiv.ofBijective g ⟨gOne,gOnto⟩)
  by_contra absent
  let sum : A⊕B → Fin p := Sum.elim Subtype.val Subtype.val
  have once : Function.Injective sum := by
    rintro (a|b) (a'|b') same
    · exact congrArg Sum.inl (Subtype.ext same)
    · change a.val=b'.val at same
      exact False.elim (absent ⟨a.val,a.property,same.symm ▸ b'.property⟩)
    · change b.val=a'.val at same
      exact False.elim (absent ⟨a'.val,a'.property,same ▸ b.property⟩)
    · exact congrArg Sum.inr (Subtype.ext same)
  have count := Fintype.card_le_of_injective sum once
  rw [Fintype.card_sum,Fintype.card_fin,first,last] at count
  change p+1≤TwoPathExtension.degree G.Adj x+TwoPathExtension.degree G.Adj y at dense
  omega

def CycleOrder {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ rim : Fin 43 → V, Function.Injective rim ∧ ∀ i,G.Adj (rim i) (rim (i+1))

private theorem pull {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=43) {u v : V} (distinct : u≠v)
    (density : 43≤G.degree u+G.degree v)
    (cycle : CycleOrder ((closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) G distinct)) :
    CycleOrder G := by
  classical
  obtain ⟨rim,once,edge⟩ := cycle
  by_cases ready : ∀ i : Fin 43,G.Adj (rim i) (rim (i+1))
  · exact ⟨rim,once,ready⟩
  push Not at ready
  obtain ⟨gap,missing⟩ := ready
  have endpoints (i : Fin 43) (absent : ¬G.Adj (rim i) (rim (i+1))) :
      (rim i=u ∧ rim (i+1)=v) ∨ (rim i=v ∧ rim (i+1)=u) := by
    have enlarged := edge i
    change G.Adj (rim i) (rim (i+1)) ∨ _ at enlarged
    exact enlarged.resolve_left absent
  have noDouble (i : Fin 43) : i+1+1≠i := by
    intro same
    have value := congrArg Fin.val same
    simp only [Fin.val_add] at value
    have below := i.isLt
    change ((i.val+1)%43+1)%43=i.val at value
    omega
  have unique (i : Fin 43) (absent : ¬G.Adj (rim i) (rim (i+1))) : i=gap := by
    rcases endpoints i absent with ⟨start,finish⟩|⟨start,finish⟩ <;>
      rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩
    · exact once (start.trans x.symm)
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    exact once (start.trans x.symm)
  let rotation (j : Fin 43) := (gap+1)+j
  have rotationOnce : Function.Injective rotation := by
    intro x y same
    exact add_left_cancel same
  have goesBack : rotation 42=gap := by
    dsimp [rotation]
    rw [add_assoc,show (1:Fin 43)+42=0 by decide,add_zero]
  let P : Path G.Adj (42+1) := {
    vertex := rim ∘ rotation
    injective := once.comp rotationOnce
    step := by
      intro i
      have step : rotation i.succ=rotation i.castSucc+1 := by
        rw [show i.succ=(i.castSucc : Fin 43)+1 by
          apply Fin.ext
          rw [Fin.val_add]
          exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm]
        exact (add_assoc _ _ _).symm
      change G.Adj (rim (rotation i.castSucc)) (rim (rotation i.succ))
      rw [step]
      by_contra no
      have same := rotationOnce ((unique _ no).trans goesBack.symm)
      have value := congrArg Fin.val same
      change i.val=42 at value
      have below := i.isLt
      omega }
  have onto : Function.Surjective P.vertex := by
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨P.injective,by simp [size]⟩).2
  have sum : 43≤TwoPathExtension.degree G.Adj (P.vertex 0)+
      TwoPathExtension.degree G.Adj (P.vertex 42) := by
    have partition (x : V) : TwoPathExtension.degree G.Adj x=G.degree x :=
      (G.card_neighborSet_eq_degree x)
    rw [partition,partition]
    change 43≤G.degree (rim (rotation 0))+G.degree (rim (rotation 42))
    rw [goesBack,show rotation 0=gap+1 by simp [rotation]]
    rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> omega
  obtain ⟨j,near,far⟩ := endpoint_chords P onto sum
  obtain ⟨Q,closes⟩ := diracCycleFact% P j near far
  refine ⟨Q.vertex,Q.injective,?_⟩
  intro i
  by_cases last : i.val=42
  · have equal : i=42 := Fin.ext last
    subst i
    exact closes
  let k : Fin 42 := ⟨i.val,by have := i.isLt;omega⟩
  have left : k.castSucc=i := Fin.ext rfl
  have right : k.succ=i+1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm
  have link : G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) := Q.step k
  rwa [left,right] at link

theorem complete {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=43)
    (choose_edge : ∀ H : SimpleGraph V,G≤H → (¬ ∀ x y : V,x≠y → H.Adj x y) →
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ 43≤H.degree u+H.degree v) : CycleOrder G := by
  classical
  let capacity := (⊤ : SimpleGraph V).edgeFinset.card
  have descend : ∀ k,∀ H : SimpleGraph V,G≤H → capacity-H.edgeFinset.card=k → CycleOrder H := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H covered missingCount
      by_cases full : ∀ x y : V,x≠y → H.Adj x y
      · let index : Fin 43 ≃ V := (Fin.castOrderIso size.symm).toEquiv.trans (Fintype.equivFin V).symm
        exact ⟨index,index.injective,fun i=>full _ _ (fun same=>by
          have equal := congrArg Fin.val (index.injective same)
          rw [Fin.val_add] at equal
          change i.val=(i.val+1)%43 at equal
          have := i.isLt
          omega)⟩
      obtain ⟨u,v,distinct,missing,sum⟩ := choose_edge H covered full
      let J := (closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) H distinct
      have sub : H≤J := fun _ _ edge=>Or.inl edge
      have newEdge : J.Adj u v := Or.inr (Or.inl ⟨rfl,rfl⟩)
      have strictly : H<J := lt_of_le_not_ge sub (fun reverse=>missing (reverse newEdge))
      have grew := Finset.card_lt_card (edgeFinset_strict_mono strictly)
      have cap : J.edgeFinset.card≤capacity := Finset.card_le_card (edgeFinset_mono le_top)
      have smaller : capacity-J.edgeFinset.card<k := by omega
      exact pull H size distinct sum (ih _ smaller J (covered.trans sub) rfl)
  exact descend _ G le_rfl rfl

#print axioms complete
end Erdos556External.C43CycleClosure
