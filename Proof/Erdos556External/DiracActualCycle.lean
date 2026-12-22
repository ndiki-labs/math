module
import all Erdos556External.BicycleCyclePair
import all Erdos556External.LayerRoutes
import all Erdos556External.TwoPathExtension
import Mathlib.Data.Nat.Find

/-! Christian Hissibini. The Dirac cycle argument with genuine longest
paths and graph degrees. It supplies the two-endpoint deletion used in
the panconnectivity argument for the small-cut branch. -/
namespace Erdos556External.DiracActualCycle

open SimpleGraph Erdos556.OddWindows LayerRoutes RamseyC9
open Erdos556External.ActualOddBase
set_option autoImplicit false
universe u

private theorem longest {V : Type u} [Fintype V] (G : SimpleGraph V)
    (nonempty : Nonempty V) :
    ∃ p : Nat,∃ P : Path G.Adj (p+1),∀ r : Nat,Path G.Adj (r+1) → r≤p := by
  classical
  obtain ⟨x⟩ := nonempty
  let allowed : Nat → Prop := fun r => Nonempty (Path G.Adj (r+1))
  have initial : allowed 0 := ⟨⟨fun _ => x,fun i j _ => Fin.ext (by have hi := i.isLt;have hj := j.isLt;omega),Fin.elim0⟩⟩
  let p := Nat.findGreatest allowed (Fintype.card V)
  obtain ⟨path⟩ : allowed p := Nat.findGreatest_spec (Nat.zero_le _) initial
  refine ⟨p,path,?_⟩
  intro r P
  have count := Fintype.card_le_of_injective P.vertex P.injective
  simp only [Fintype.card_fin] at count
  by_contra short
  exact Nat.findGreatest_is_greatest (P := allowed)
    (show Nat.findGreatest allowed (Fintype.card V)<r from Nat.lt_of_not_ge short)
    (show r≤Fintype.card V by omega) ⟨P⟩

private theorem adjacent_on_path {V : Type u} {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (maximal : ∀r : Nat,Path G.Adj (r+1) → r≤p) :
    (∀ v,G.Adj (P.vertex ⟨0,by omega⟩) v → ∃ i,P.vertex i=v) ∧
    (∀ v,G.Adj (P.vertex ⟨p,by omega⟩) v → ∃ i,P.vertex i=v) := by
  classical
  let support := List.ofFn P.vertex
  let route : Route G.Adj support p (P.vertex ⟨0,by omega⟩) (P.vertex ⟨p,by omega⟩) :=
    ⟨P,rfl,rfl,fun i => List.mem_ofFn.2 ⟨i,rfl⟩⟩
  constructor
  · intro v edge
    by_contra absent
    have fresh : v∉support := fun member => absent (List.mem_ofFn.1 member)
    have size := maximal (p+1) (route.prepend v fresh edge.symm).path
    omega
  · intro v edge
    by_contra absent
    have fresh : v∉support := fun member => absent (List.mem_ofFn.1 member)
    have size := maximal (p+1) (route.append v fresh edge).path
    omega

/-- Pair the terminal neighbours one index apart. Both families
exhaust the real neighbourhoods when the path is longest. -/
private theorem endpoint_chords {V : Type u} [Fintype V] {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (maximal : ∀r : Nat,Path G.Adj (r+1) → r≤p)
    (dense : ∀ v,Fintype.card V≤2*TwoPathExtension.degree G.Adj v) :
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
  have on := adjacent_on_path P maximal
  have fOnto : Function.Surjective f := by
    intro v
    obtain ⟨i,atI⟩ := on.2 v.val v.property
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
    obtain ⟨i,atI⟩ := on.1 v.val v.property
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
  have pathCount := Fintype.card_le_of_injective P.vertex P.injective
  have left := dense x
  have right := dense y
  simp only [Fintype.card_fin] at pathCount
  omega

private def suffixFlip {p : Nat} (j : Fin p) (i : Fin (p+1)) : Fin (p+1) :=
  if before : i.val≤j.val then i else ⟨j.val+1+p-i.val,by have := i.isLt;omega⟩

private theorem flip_indices {p : Nat} (j : Fin p) : Function.Injective (suffixFlip j) := by
  intro i i' equal
  have h := i.isLt
  have h' := i'.isLt
  have keep (a : Fin (p+1)) (atMost : a.val≤j.val) : suffixFlip j a=a :=
    dite_eq_left atMost
  have reverse (a : Fin (p+1)) (after : ¬a.val≤j.val) :
      (suffixFlip j a).val=j.val+1+p-a.val := by
    rw [suffixFlip,dite_eq_right after]
  by_cases left : i.val≤j.val
  · rw [keep i left] at equal
    by_cases right : i'.val≤j.val
    · exact equal.trans (keep i' right)
    · have values := congrArg Fin.val equal
      rw [reverse i' right] at values
      exact Fin.ext (by omega)
  by_cases right : i'.val≤j.val
  · have values := congrArg Fin.val equal
    rw [reverse i left,keep i' right] at values
    exact Fin.ext (by omega)
  have values := congrArg Fin.val equal
  rw [reverse i left,reverse i' right] at values
  exact Fin.ext (by omega)

private theorem closed_order {V : Type u} [Fintype V] {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (j : Fin p)
    (near : G.Adj (P.vertex ⟨p,by omega⟩) (P.vertex j.castSucc))
    (far : G.Adj (P.vertex ⟨0,by omega⟩) (P.vertex j.succ)) :
    ∃ Q : Path G.Adj (p+1),G.Adj (Q.vertex ⟨p,by omega⟩) (Q.vertex ⟨0,by omega⟩) := by
  let Q : Path G.Adj (p+1) :=
    { vertex := P.vertex ∘ suffixFlip j
      injective := P.injective.comp (flip_indices j)
      step := by
        intro i
        have iLt := i.isLt
        have jLt := j.isLt
        by_cases same : i.val=j.val
        · have atBoundary : suffixFlip j ⟨i.val,by omega⟩=j.castSucc := by
            unfold suffixFlip
            rw [dite_eq_left (show i.val≤j.val by omega)]
            exact Fin.ext same
          have farBoundary : suffixFlip j ⟨i.val+1,by omega⟩=⟨p,by omega⟩ := by
            unfold suffixFlip
            rw [dite_eq_right (show ¬i.val+1≤j.val by omega)]
            exact Fin.ext (by change j.val+1+p-(i.val+1)=p;omega)
          simpa only [Function.comp_apply,atBoundary,farBoundary] using near.symm
        by_cases before : i.val<j.val
        · simpa only [Function.comp_apply,suffixFlip,dif_pos (show i.val≤j.val by omega),
            dif_pos (show i.val+1≤j.val by omega)] using P.step i
        have iRev : j.val+1+p-(i.val+1)+1=j.val+1+p-i.val := by omega
        have back := (P.step ⟨j.val+1+p-(i.val+1),by omega⟩).symm
        simpa only [Function.comp_apply,suffixFlip,dif_neg (show ¬i.val≤j.val by omega),
          dif_neg (show ¬i.val+1≤j.val by omega),iRev] using back }
  refine ⟨Q,?_⟩
  have jLt := j.isLt
  have last : suffixFlip j ⟨p,by omega⟩=j.succ := by
    unfold suffixFlip
    rw [dite_eq_right (show ¬p≤j.val by omega)]
    exact Fin.ext (by change j.val+1+p-p=j.val+1;omega)
  let zero : Fin (p+1) := ⟨0,by omega⟩
  have first : suffixFlip j zero=zero := dite_eq_left (show 0≤j.val from Nat.zero_le _)
  change G.Adj (P.vertex (suffixFlip j ⟨p,by omega⟩)) (P.vertex (suffixFlip j zero))
  rw [last,first]
  exact far.symm

private theorem outside_contact {V : Type u} [Fintype V] {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (v : V)
    (many : Fintype.card V<p+1+TwoPathExtension.degree G.Adj v) :
    ∃ j,G.Adj v (P.vertex j) := by
  classical
  by_contra absent
  let union : (Fin (p+1))⊕{w // G.Adj v w} → V := Sum.elim P.vertex Subtype.val
  have once : Function.Injective union := by
    rintro (i|w) (j|z) same
    · exact congrArg Sum.inl (P.injective same)
    · change P.vertex i=z.val at same
      exact False.elim (absent ⟨i,same.symm ▸ z.property⟩)
    · change w.val=P.vertex j at same
      exact False.elim (absent ⟨j,same ▸ w.property⟩)
    · exact congrArg Sum.inr (Subtype.ext same)
  have count := Fintype.card_le_of_injective union once
  simp only [Fintype.card_sum,Fintype.card_fin] at count
  change p+1+TwoPathExtension.degree G.Adj v≤Fintype.card V at count
  exact (not_lt_of_ge count) many

/-- A graph of order at least three and minimum degree at least half
its order contains a Hamilton cycle on the full vertex type. -/
theorem hamiltonian {V : Type u} [Fintype V] (G : SimpleGraph V)
    (three : 3≤Fintype.card V)
    (dense : ∀ v,Fintype.card V≤2*TwoPathExtension.degree G.Adj v) :
    (labelled G).HasCycleLength (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  let H := labelled G
  have nonempty : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p,P,maximal⟩ := longest G nonempty
  obtain ⟨j,near,far⟩ := endpoint_chords P maximal dense
  obtain ⟨Q,close⟩ := closed_order P j near far
  let indexed := BicycleCyclePair.labelledPath G Q
  have finish : H.Adj (e (Q.vertex ⟨p,by omega⟩)) (e (Q.vertex ⟨0,by omega⟩)) := by
    simpa [H,labelled,e] using close
  have rim : ∀ i,H.Adj (indexed.vertex i) (indexed.vertex (cycleStep i 1)) :=
    H.cycle_embedding_of_closed_path indexed finish
  have cap := Fintype.card_le_of_injective Q.vertex Q.injective
  simp only [Fintype.card_fin] at cap
  have full : p+1=Fintype.card V := by
    by_contra short
    have notOnto : ¬Function.Surjective Q.vertex := by
      intro onto
      have back := Fintype.card_le_of_surjective Q.vertex onto
      simp only [Fintype.card_fin] at back
      omega
    obtain ⟨v,missing⟩ : ∃ v,∀ i,Q.vertex i≠v := by
      by_contra! h
      exact notOnto h
    let x := P.vertex ⟨0,by omega⟩
    have atLeast := dense x
    -- The start vertex itself is absent from its neighbourhood on P.
    have strict : TwoPathExtension.degree G.Adj x<p+1 := by
      let f : {v // G.Adj x v} → Fin (p+1) := fun v =>
        Classical.choose ((adjacent_on_path P maximal).1 v.val v.property)
      have fa (v : {v // G.Adj x v}) : P.vertex (f v)=v.val :=
        Classical.choose_spec ((adjacent_on_path P maximal).1 v.val v.property)
      have pos (v : {v // G.Adj x v}) : 0<(f v).val := by
        by_contra no
        have z : f v=(⟨0,by omega⟩ : Fin (p+1)) := Fin.ext (by change (f v).val=0;omega)
        have atX : x=v.val := (congrArg P.vertex z).symm.trans (fa v)
        exact G.irrefl (atX.symm ▸ v.property)
      let e' : {v // G.Adj x v} → Fin p := fun v =>
        ⟨(f v).val-1,by have fit := (f v).isLt;have positive := pos v;omega⟩
      have once : Function.Injective e' := by
        intro a b same
        have eq := congrArg Fin.val same
        have ap := pos a
        have bp := pos b
        change (f a).val-1=(f b).val-1 at eq
        exact Subtype.ext ((fa a).symm.trans ((congrArg P.vertex (Fin.ext (by omega))).trans (fa b)))
      have size := Fintype.card_le_of_injective e' once
      rw [Fintype.card_fin] at size
      change TwoPathExtension.degree G.Adj x≤p at size
      omega
    have other := dense v
    obtain ⟨i,link⟩ := outside_contact Q v (by omega)
    let R := H.path_along_cycle indexed.vertex indexed.injective rim i (l := p) (by omega)
    have fresh (a : Fin (p+1)) : R.reverse.vertex a≠e v := by
      intro equal
      exact missing (cycleStep i a.rev.val) (e.injective equal)
    have attach : H.Adj (indexed.vertex i) (e v) := by
      change G.Adj (e.symm (e (Q.vertex i))) (e.symm (e v))
      simpa only [Equiv.symm_apply_apply] using link.symm
    let extend := R.reverse.snoc (e v) fresh attach
    let long : Path G.Adj (p+2) :=
      ⟨fun a => e.symm (extend.vertex a),e.symm.injective.comp extend.injective,fun a =>
        extend.consecutive a⟩
    have tooLong := maximal (p+1) long
    omega
  simpa only [full] using (show H.HasCycleLength (p+1) from ⟨indexed.vertex,indexed.injective,rim⟩)

#check hamiltonian
#print axioms hamiltonian

end Erdos556External.DiracActualCycle
