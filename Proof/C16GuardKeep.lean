module
import all C16GuardPlans
namespace Erdos556External.C16GuardKeep
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes ShortExteriorSplice C16GuardData C16GuardPlans
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
universe u

def tag {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} (Q : Path G.Adj 4) {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (z : Exterior P Q apart) (x : Option (Fin 4)) := x.elim z.val.val Q.vertex

private theorem obstacle {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬ExtendsBy P (15-p))
    (hi : p≤13) (m a b : Fin 4)
    (actual : ∀ i j : Fin 4,adj m i j → G.Adj (Q.vertex i) (Q.vertex j))
    (z : Exterior P Q apart) (touch : G.Adj (Q.vertex b) z.val.val)
    (g : Bool) (i j : Fin (p+1)) (hit : banned p m a b g (gap i.val j.val)=true)
    (left : G.Adj (Q.vertex a) (P.vertex i)) (right : G.Adj (tag Q z (endOf b g)) (P.vertex j)) : False := by
  let d := gap i.val j.val
  let F := tag Q z
  have once : Function.Injective F := by
    intro x y eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (z.property y (Subtype.ext eq.symm)).elim
    | some x =>
      cases y with
      | none => exact (z.property x (Subtype.ext eq)).elim
      | some y => exact congrArg some (Q.injective eq)
  have physical (x y : Option (Fin 4)) (e : edge m b x y) : G.Adj (F x) (F y) := by
    cases x with
    | none =>
      cases y with
      | none => exact e.elim
      | some y => change y=b at e;subst y;exact touch.symm
    | some x =>
      cases y with
      | none => change x=b at e;subst x;exact touch
      | some y => exact actual x y e
  change banned p m a b g d=true at hit
  simp only [banned,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_false_iff_not] at hit
  have cost : limit m a b g d≤15-p := by
    unfold limit
    split
    · rename_i hh
      have stop := hit.2 hh.1
      have : p≤12 := by
        by_contra! h
        exact stop ⟨hh.2.1,hh.2.2.1,hh.2.2.2,h⟩
      omega
    omega
  have contradiction (f : Bool) (x y : Fin (p+1)) (before : x.val<y.val)
      (distance : d=y.val-x.val)
      (enter : G.Adj (P.vertex x) (F (if f then some a else endOf b g)))
      (leave : G.Adj (F (if f then endOf b g else some a)) (P.vertex y)) : False := by
    let R := stretch m a b g f d
    obtain ⟨positive,low,high,first,last,chain⟩ := C16GuardData.valid m a b g f ⟨d,hit.1.1.2⟩ hit.1.2
    change 0<d at positive
    change d≤R.length at low
    change R.length+1≤d+limit m a b g d at high
    let n := R.length-1
    have sizeR : R.length=n+1 := by omega
    obtain ⟨U,vertices⟩ := carrier G F once none R (edge m b) chain physical n sizeR
    have safe (s : Fin (p+1)) (l : Fin (n+1)) : P.vertex s≠U.vertex l := by
      rw [vertices]
      generalize atIndex none R l.val=zTag
      cases zTag with
      | none => exact z.val.property s
      | some l => exact apart s l
    have firstU : U.vertex 0=F (if f then some a else endOf b g) := by
      rw [vertices];exact congrArg F first
    have lastU : U.vertex (Fin.last n)=F (if f then endOf b g else some a) := by
      rw [vertices];exact congrArg F last
    exact absent (C16Splice.insert G P U safe x y before
      (by omega) (by omega)
      (by rwa [firstU]) (by rwa [lastU]))
  have pos := hit.1.1.1
  dsimp [d,gap] at pos
  by_cases order : i.val < j.val
  · exact contradiction true i j order (by dsimp [d,gap];omega) left.symm right
  exact contradiction false j i (by omega) (by dsimp [d,gap];omega) right.symm left

theorem prepare {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (floor : 11≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬ExtendsBy P (15-p))
    (standard : ¬Extends P) (lo : 10≤p) (hi : p≤13)
    (i j : Fin (p+1)) (shape : i.val+7=j.val ∨ (p=13 ∧ i.val+8=j.val))
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (m r : Fin 4) (center : r=1 ∨ r=2)
    (actual : ∀ a b : Fin 4,adj m a b → G.Adj (Q.vertex a) (Q.vertex b)) :
    ∃ keep : Finset (Fin (p+1)), (∑ a : Fin 4,contacts P (Q.vertex a))≤keep.card+debt m p (j.val-i.val) ∧
      ∀ k ∈ keep,∀ z : Exterior P Q apart,
        G.Adj (Q.vertex r) z.val.val → ¬G.Adj z.val.val (P.vertex k) := by
  classical
  let g := j.val-i.val
  have meet := show i.val+g=j.val by dsimp [g]; omega
  obtain ⟨R,cert⟩ := certificate p i.val g lo hi (by omega) (by omega) m r center
  have block (a b : Fin 4) (s t : Fin (p+1))
      (left : G.Adj (Q.vertex a) (P.vertex s)) (right : G.Adj (Q.vertex b) (P.vertex t))
      (bad : banned p m a b false (gap s.val t.val)=true) : False := by
    let Z := Exterior P Q apart
    let core : Outside P := ⟨Q.vertex b,fun k=>apart k b⟩
    have delta := minimum (Q.vertex b)
    rw [ShortWindowDetours.two_path_degree_split G P Q apart core,
      exterior_rows G P Q apart (fun _=>core) 0] at delta
    change δ≤contacts P (Q.vertex b)+contacts Q (Q.vertex b)+
      Fintype.card {z : Z // G.Adj (Q.vertex b) z.val.val} at delta
    have sparse := BicycleLengthBound.contacts_sparse G P standard (Q.vertex b) (fun k=>apart k b)
    have internal : contacts Q (Q.vertex b)≤3 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q b
    have neighbors : 0<Fintype.card {z : Z // G.Adj (Q.vertex b) z.val.val} := by omega
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp neighbors
    exact obstacle G P Q apart absent hi m a b actual u.val u.property false s t bad left right
  let C := {a : Fin 4 × Fin (p+1) // G.Adj (Q.vertex a.1) (P.vertex a.2)}
  let shift (a : C) := code R a.val.1 a.val.2
  have allowed (a : C) : permits p m i.val g a.val.1 a.val.2=true := by
    simp only [permits,meet,Bool.not_eq_true',Bool.or_eq_false_iff]
    exact ⟨Bool.eq_false_iff.mpr (block _ _ _ _ enter.symm a.property),
      Bool.eq_false_iff.mpr (block _ _ _ _ leave a.property)⟩
  have shiftOnce : Function.Injective shift := by
    intro a b same
    rcases (cert _ _ (allowed a)).2.2 _ _ same with ⟨row,col⟩|collision
    · exact Subtype.ext (Prod.ext row col)
    exact (block _ _ _ _ a.property b.property collision).elim
  let keep : Finset (Fin (p+1)) := Finset.univ.filter (fun i=>∃ a : C,shift a=i.val)
  have atKeep {i : Fin (p+1)} : i∈keep ↔ ∃ a : C,shift a=i.val := by simp [keep]
  let encode (a : C) : {i // i∈keep} ⊕ Fin (debt m p g) :=
    if h : shift a<p+1 then Sum.inl ⟨⟨shift a,h⟩,atKeep.mpr ⟨a,rfl⟩⟩
    else Sum.inr ⟨shift a-(p+1),by
      have hmax : shift a<p+1+debt m p g := (cert _ _ (allowed a)).1
      omega⟩
  let decode : {i // i∈keep} ⊕ Fin (debt m p g) → Nat :=
    Sum.elim (fun i=>i.val.val) (fun j=>j.val+(p+1))
  have recovers (a : C) : decode (encode a)=shift a := by
    unfold encode
    split
    · rfl
    · dsimp [decode]; omega
  have cardCode := Fintype.card_le_of_injective encode
    (fun (a b : C) h=>shiftOnce ((recovers a).symm.trans ((congrArg decode h).trans (recovers b))))
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] at cardCode
  let index : C ≃ (Σ i : Fin 4,{j : Fin (p+1) // G.Adj (Q.vertex i) (P.vertex j)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 4,contacts P (Q.vertex r)) at cardRows
  refine ⟨keep,by dsimp [g] at cardCode;omega,?_⟩
  intro t hit z touch into
  obtain ⟨a,mapped⟩ := atKeep.mp hit
  have mapped' : code R a.val.1 a.val.2=t.val := mapped
  have carried := (cert _ _ (allowed a)).2.1 (by rw [mapped'];exact t.isLt)
  rw [mapped'] at carried
  exact obstacle G P Q apart absent hi m a.val.1 r actual z touch true a.val.2 t carried a.property into

#print axioms prepare
end Erdos556External.C16GuardKeep
