module
import all C14DualData

namespace Erdos556External.C14DualKeep
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C14RouteData C14DualData
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
universe u

structure Support {V : Type u} {p : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (m : Fin 7) (F : Fin 6→V) : Prop where
  physical : ∀ a b,adj m a b → G.Adj (F a) (F b)
  away : ∀ i a,active m a → P.vertex i≠F a
  once : ∀ a b,active m a → active m b → F a=F b → a=b
  first : F 0=Q.vertex 0
  last : F 3=Q.vertex 3
  one : F 1=Q.vertex 1
  two : F 2=Q.vertex 2

private theorem obstruction {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (standard : ¬Extends P) (m : Fin 7) (F : Fin 6→V) (data : Support P Q m F)
    (a b : Fin 6) (g : Bool) (z : V)
    (fresh : g=true → (∀ i,P.vertex i≠z) ∧ (∀ x,active m x → F x≠z) ∧ G.Adj (F b) z)
    (i j : Fin (p+1)) (hit : banned m a b g (gap i.val j.val)=true)
    (left : G.Adj (F a) (P.vertex i))
    (right : G.Adj ((endOf b g).elim z F) (P.vertex j)) : False := by
  let tag (x : Option (Fin 6)) := x.elim z F
  have inject (x y : Option (Fin 6)) (okX : allowed m g x) (okY : allowed m g y)
      (eq : tag x=tag y) : x=y := by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact ((fresh okX).2.1 y okY eq.symm).elim
    | some x =>
      cases y with
      | none => exact ((fresh okY).2.1 x okX eq).elim
      | some y => exact congrArg some (data.once x y okX okY eq)
  have physical (x y : Option (Fin 6)) (okX : allowed m g x) (okY : allowed m g y)
      (e : edge m b x y) : G.Adj (tag x) (tag y) := by
    cases x with
    | none =>
      cases y with
      | none => exact e.elim
      | some y => change y=b at e;subst y;exact (fresh okX).2.2.symm
    | some x =>
      cases y with
      | none => change x=b at e;subst x;exact (fresh okY).2.2
      | some y => exact data.physical _ _ e
  have safe (s : Fin (p+1)) (x : Option (Fin 6)) (okX : allowed m g x) : P.vertex s≠tag x := by
    cases x with
    | none => exact (fresh okX).1 s
    | some x => exact data.away s x okX
  let d := gap i.val j.val
  change banned m a b g d=true at hit
  simp only [banned,Bool.and_eq_true,decide_eq_true_eq] at hit
  have blocked (f : Bool) (x y : Fin (p+1)) (before : x.val<y.val)
      (distance : d=y.val-x.val)
      (enter : G.Adj (P.vertex x) (tag (if f then some a else endOf b g)))
      (leave : G.Adj (tag (if f then endOf b g else some a)) (P.vertex y)) : False := by
    let R := stretch m a b g f d
    obtain ⟨positive,low,high,first,last,chain,allowedR⟩ := C14RouteData.valid m a b g f ⟨d,hit.1.2⟩ hit.2
    change 0<d at positive
    change d≤R.length at low
    change R.length≤d+1 at high
    let n := R.length-1
    have sizeR : R.length=n+1 := by omega
    let u (t : Fin (n+1)) := atIndex none R t.val
    have ok (t : Fin (n+1)) : allowed m g (u t) := allowedR ⟨t.val,by change _<R.length;omega⟩
    let U : Path G.Adj (n+1) :=
      ⟨fun t=>tag (u t),
       fun t v eq=>Odd35LocalRoute.injective none R sizeR chain.1
         (inject _ _ (ok t) (ok v) eq),
       fun t=>physical _ _ (ok t.castSucc) (ok t.succ) (chain.2 ⟨t.val,by change _<R.length-1;omega⟩)⟩
    have firstU : U.vertex ⟨0,by omega⟩=tag (if f then some a else endOf b g) := congrArg tag first
    have lastU : U.vertex ⟨n,by omega⟩=tag (if f then endOf b g else some a) := congrArg tag last
    exact standard (bridge_detour P U (fun s t=>safe s _ (ok t)) x y before
      (by omega) (by omega) (by rwa [firstU]) (by rwa [lastU]))
  have pos := hit.1.1
  dsimp [d,gap] at pos
  by_cases order : i.val < j.val
  · exact blocked true i j order (by dsimp [d,gap];omega) left.symm right
  exact blocked false j i (by omega) (by dsimp [d,gap];omega) right.symm left

theorem prepare {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (standard : ¬Extends P) (lo : 8≤p) (hi : p≤11)
    (i j : Fin (p+1)) (shape : i.val+6=j.val ∨ (10≤p ∧ i.val+7=j.val))
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (m : Fin 7) (F : Fin 6→V) (data : Support P Q m F) :
    ∃ U W : Finset (Fin (p+1)),(∑ a : Fin 4,contacts P (F (row m a)))+bonus m p (j.val-i.val)≤U.card+W.card ∧
      (∀ t∈U,∀ z : V,(∀ s,P.vertex s≠z) → (∀ x,active m x → F x≠z) →
        G.Adj (Q.vertex 1) z → ¬G.Adj z (P.vertex t)) ∧
      (∀ t∈W,∀ z : V,(∀ s,P.vertex s≠z) → (∀ x,active m x → F x≠z) →
        G.Adj (Q.vertex 2) z → ¬G.Adj z (P.vertex t)) := by
  classical
  let g := j.val-i.val
  have meet : i.val+g=j.val := by unfold g;omega
  obtain ⟨R,verified⟩ := certificate p i.val g lo hi (by omega) (by omega) m
  have anchor0 : G.Adj (F 0) (P.vertex i) := by rw [data.first];exact enter.symm
  have anchor3 : G.Adj (F 3) (P.vertex j) := by rw [data.last];exact leave
  have veto (a b : Fin 6) (s t : Fin (p+1))
      (left : G.Adj (F a) (P.vertex s)) (right : G.Adj (F b) (P.vertex t))
      (bad : banned m a b false (gap s.val t.val)=true) : False :=
    obstruction G P Q standard m F data a b false (F 0) (fun h=>Bool.noConfusion h) s t bad left right
  let C := {x : Fin 4 × Fin (p+1) // G.Adj (F (row m x.1)) (P.vertex x.2)}
  let A := C ⊕ Fin (bonus m p g)
  let val (a : C) := code R a.val.1 a.val.2
  let enc : A→Nat := Sum.elim val (fun t=>spare R p t.val)
  have ok (a : C) : permits m i.val g a.val.1 a.val.2=true := by
    simp only [permits,meet,Bool.not_eq_true',Bool.or_eq_false_iff]
    exact ⟨Bool.eq_false_iff.mpr (veto _ _ _ _ anchor0 a.property),
      Bool.eq_false_iff.mpr (veto _ _ _ _ anchor3 a.property)⟩
  have once : Function.Injective enc := by
    rintro (a|a) (b|b) eq
    · rcases (verified.1 _ _ (ok a)).2.2.1 _ _ eq with ⟨x,y⟩|bad
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext x y))
      exact (veto _ _ _ _ a.property b.property bad).elim
    · exact ((verified.1 _ _ (ok a)).2.2.2 b eq).elim
    · exact ((verified.1 _ _ (ok b)).2.2.2 a eq.symm).elim
    exact congrArg Sum.inr ((verified.2 a).2.2 b eq)
  have bound (a : A) : enc a<2*(p+1) := by
    rcases a with a|a
    · exact (verified.1 _ _ (ok a)).1
    exact (verified.2 a).1
  let U := (Finset.univ : Finset (Fin (p+1))).filter (fun t=>∃ a,enc a=t.val)
  let W := (Finset.univ : Finset (Fin (p+1))).filter (fun t=>∃ a,enc a=t.val+(p+1))
  have atU {t : Fin (p+1)} : t∈U ↔ ∃ a,enc a=t.val := by simp [U]
  have atW {t : Fin (p+1)} : t∈W ↔ ∃ a,enc a=t.val+(p+1) := by simp [W]
  let pack (a : A) : {t//t∈U} ⊕ {t//t∈W} :=
    if h : enc a<p+1 then .inl ⟨⟨enc a,h⟩,atU.mpr ⟨a,rfl⟩⟩
    else .inr ⟨⟨enc a-(p+1),by have := bound a;omega⟩,atW.mpr ⟨a,by dsimp;omega⟩⟩
  let decode : {t//t∈U} ⊕ {t//t∈W}→Nat :=
    Sum.elim (fun t=>t.val.val) (fun t=>t.val.val+(p+1))
  have inverse (a : A) : decode (pack a)=enc a := by
    unfold pack;split
    · rfl
    dsimp [decode];omega
  have count := Fintype.card_le_of_injective pack
    (fun a b eq=>once ((inverse a).symm.trans ((congrArg decode eq).trans (inverse b))))
  change Fintype.card (C ⊕ Fin (bonus m p g))≤_ at count
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at count
  let index : C ≃ (Σ a : Fin 4,{t : Fin (p+1) // G.Adj (F (row m a)) (P.vertex t)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ a : Fin 4,contacts P (F (row m a))) at cardRows
  rw [cardRows] at count
  have forbid (a : A) (t : Fin (p+1)) (eq : col p (enc a)=t.val)
      (z : V) (outside : ∀ s,P.vertex s≠z) (other : ∀ x,active m x → F x≠z)
      (touch : G.Adj (F (side p (enc a))) z) (into : G.Adj z (P.vertex t)) : False := by
    have blocked (b : Fin 6) (s : Fin (p+1)) (hit : G.Adj (F b) (P.vertex s))
        (stop : banned m b (side p (enc a)) true (gap s.val (col p (enc a)))=true) : False := by
      rw [eq] at stop
      exact obstruction G P Q standard m F data b _ true z
        (fun _=>⟨outside,other,touch⟩) s t stop hit into
    have anchored (hit : fromAnchor m p i.val g (enc a)=true) : False := by
      simp only [fromAnchor,meet,Bool.or_eq_true] at hit
      exact hit.elim (blocked _ _ anchor0) (blocked _ _ anchor3)
    rcases a with a|a
    · exact (verified.1 _ _ (ok a)).2.1.elim anchored (blocked _ _ a.property)
    exact anchored (verified.2 a).2.1
  refine ⟨U,W,count,?_,?_⟩
  · intro t hit z outside other touch into
    obtain ⟨a,eq⟩ := atU.mp hit
    exact forbid a t (by simp [col,eq,t.isLt]) z outside other
      (by simp only [side,eq,ite_eq_left t.isLt,data.one];exact touch) into
  intro t hit z outside other touch into
  obtain ⟨a,eq⟩ := atW.mp hit
  have large : ¬enc a<p+1 := by omega
  exact forbid a t (by rw [col,ite_eq_right large,eq];omega) z outside other
    (by rw [side,ite_eq_right large,data.two];exact touch) into

#print axioms prepare
end Erdos556External.C14DualKeep
