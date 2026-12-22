module
public meta import Lean.PrivateName
import all Odd22TileChoose
import all OddDiagonalGapBudget

namespace Erdos556External.Odd22TriangleTiles
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open Odd29ContactBlocks Odd22TileChoose
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
universe u

macro "oldSplice%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddDiagonalGapBudget
    `Erdos556External.OddDiagonalGapBudget.splice))

private theorem splice_descending {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    {i i' : Fin (p+1)} {j j' : Fin (q+1)}
    (pOrder : i.val< i'.val) (qOrder : j'.val≤ j.val)
    (gapLo : j.val-j'.val≤ i'.val-i.val) (gapHi : i'.val-i.val≤ j.val-j'.val+1)
    (enter : G.Adj (P.vertex i) (Q.vertex j)) (leave : G.Adj (P.vertex i') (Q.vertex j')) :
    Extends P := by
  let r := j.val-j'.val
  let atIndex (a : Fin (r+1)) : Fin (q+1) := ⟨j.val-a.val,by have top:=j.isLt;omega⟩
  let R : Path G.Adj (r+1) :=
    ⟨fun a=>Q.vertex (atIndex a),
      fun a b eq=>by
        have same := congrArg Fin.val (Q.injective eq)
        change j.val-a.val=j.val-b.val at same
        apply Fin.ext
        have ha:=a.isLt;have hb:=b.isLt
        unfold r at ha hb
        omega,
      fun a=>by
        let b : Fin q := ⟨j.val-(a.val+1),by
          have top:=j.isLt; have room:=a.isLt
          unfold r at room
          omega⟩
        have first : b.castSucc=atIndex a.succ := Fin.ext rfl
        have second : b.succ=atIndex a.castSucc := by
          apply Fin.ext
          change j.val-(a.val+1)+1=j.val-a.val
          have room:=a.isLt
          unfold r at room
          omega
        have edge := (Q.step b).symm
        change G.Adj (Q.vertex b.succ) (Q.vertex b.castSucc) at edge
        rw [first,second] at edge
        exact edge⟩
  have first : R.vertex ⟨0,by omega⟩=Q.vertex j := by
    apply congrArg Q.vertex
    exact Fin.ext (by simp [atIndex])
  have last : R.vertex ⟨r,by omega⟩=Q.vertex j' := by
    apply congrArg Q.vertex
    apply Fin.ext
    change j.val-r=j'.val
    unfold r
    omega
  exact bridge_detour P R (fun i a=>apart i (atIndex a)) i i' pOrder
    (by unfold r;omega) (by unfold r;omega) (by rwa [first]) (by rw [last];exact leave.symm)

private def distance (a b : Nat) : Nat := max a b-min a b

private def checkDistance (row col : Nat) : Bool :=
  if col=0 then decide (row≠1) else decide (row≠col ∧ row+1≠col)

private def compatible {w : Nat} (a b : Label w) : Bool :=
  checkDistance (distance a.1.val b.1.val) (distance a.2.val b.2.val)

private theorem distance_shift {i j start : Nat} (hi : start≤ i) (hj : start≤ j) :
    distance (i-start) (j-start)=distance i j := by
  unfold distance
  rcases le_total i j with le | le
  · rw [max_eq_right (by omega),min_eq_left (by omega),max_eq_right le,min_eq_left le]
    omega
  rw [max_eq_left (by omega),min_eq_right (by omega),max_eq_left le,min_eq_right le]
  omega

private theorem contacts_compatible {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (absent : ¬Extends P)
    (a b : Fin 4) (i j : Fin (p+1))
    (ai : G.Adj (P.vertex i) (Q.vertex a)) (bj : G.Adj (P.vertex j) (Q.vertex b)) :
    compatible (a,i) (b,j)=true := by
  have across {a b : Fin 4} {i j : Fin (p+1)} (early : i.val<j.val)
      (ai : G.Adj (P.vertex i) (Q.vertex a)) (bj : G.Adj (P.vertex j) (Q.vertex b)) :
      distance a.val b.val≠j.val-i.val ∧ distance a.val b.val+1≠j.val-i.val := by
    have none (lo : distance a.val b.val≤ j.val-i.val)
        (hi : j.val-i.val≤distance a.val b.val+1) : False := by
      rcases le_total a.val b.val with order | order
      · simp only [distance,max_eq_right order,min_eq_left order] at lo hi
        exact absent ((oldSplice%) G P Q apart early order lo hi ai bj)
      simp only [distance,max_eq_left order,min_eq_right order] at lo hi
      exact absent (splice_descending G P Q apart early order lo hi ai bj)
    exact ⟨fun h=>none (by omega) (by omega),fun h=>none (by omega) (by omega)⟩
  rcases lt_trichotomy i.val j.val with early|eq|late
  · have x:=across early ai bj
    simpa [compatible,checkDistance,distance,max_eq_right early.le,min_eq_left early.le,show j.val-i.val≠0 by omega] using x
  · have same : i=j := Fin.ext eq
    subst j
    suffices distance a.val b.val≠1 by simpa [compatible,checkDistance,distance] using (decide_eq_true this)
    intro short
    rcases le_total a.val b.val with ordered|ordered
    · simp [distance,max_eq_right ordered,min_eq_left ordered] at short
      let edgeAt : Fin 3 := ⟨a.val,by have room:=b.isLt;omega⟩
      have first : edgeAt.castSucc=a := rfl
      have last : edgeAt.succ=b := Fin.ext (by change a.val+1=b.val;omega)
      exact free _ _ _ ai bj (first ▸ last ▸ Q.step edgeAt)
    · simp [distance,max_eq_left ordered,min_eq_right ordered] at short
      let edgeAt : Fin 3 := ⟨b.val,by have room:=a.isLt;omega⟩
      have first : edgeAt.castSucc=b := rfl
      have last : edgeAt.succ=a := Fin.ext (by change b.val+1=a.val;omega)
      exact free _ _ _ bj ai (first ▸ last ▸ Q.step edgeAt)
  · have x:=across late bj ai
    simpa [compatible,checkDistance,distance,max_eq_left late.le,min_eq_right late.le,max_comm,min_comm,
      show i.val-j.val≠0 by omega] using x

private theorem tile : possible (compatible (w:=6)) 5 (labels 6)=false := by decide +kernel

private theorem bounded (D : Finset (Label 6)) (fits : ∀ a∈D,∀ b∈D,a≠b → compatible a b=true) :
    D.card≤4 := by
  classical
  by_contra! more
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq (n:=5) (s:=D) more
  have every (a : Label 6) : a∈labels 6 := by
    exact List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,rfl⟩⟩
  have yes := succeeds compatible (labels 6) S (fun a _=>every a)
    (fun a ha b hb ne=>fits a (sub ha) b (sub hb) ne)
  rw [card,tile] at yes
  contradiction

theorem total {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (absent : ¬Extends P) (long : 11≤p) :
    (∑ a : Fin 4,contacts P (Q.vertex a))≤p := by
  classical
  let C := {z : Fin 4×Fin (p+1) // G.Adj (P.vertex z.2) (Q.vertex z.1)}
  let key (x : C) : Nat := x.val.2.val/6
  let group (k : Nat) : Finset C := Finset.univ.filter (fun x=>key x=k)
  have card (k : Nat) : (group k).card≤4 := by
    let image (x : group k) : Label 6 := ⟨x.val.val.1,⟨x.val.val.2.val%6,Nat.mod_lt _ (by decide)⟩⟩
    have once : Function.Injective image := by
      intro x y eq
      have a := congrArg Prod.fst eq
      have b := congrArg (fun u : Label 6=>u.2.val) eq
      have xi := (Finset.mem_filter.mp x.property).2
      have yi := (Finset.mem_filter.mp y.property).2
      change x.val.val.2.val/6=k at xi
      change y.val.val.2.val/6=k at yi
      change x.val.val.2.val%6=y.val.val.2.val%6 at b
      have dx := Nat.mod_add_div x.val.val.2.val 6
      have dy := Nat.mod_add_div y.val.val.2.val 6
      rw [xi] at dx
      rw [yi] at dy
      exact Subtype.ext (Subtype.ext (Prod.ext a (Fin.ext (by omega))))
    let target := Finset.univ.map ⟨image,once⟩
    have ceiling : target.card≤4 := by
      apply bounded
      intro a ha b hb _
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hb
      have h := contacts_compatible G P Q apart free absent _ _ _ _ x.val.property y.val.property
      have xi := (Finset.mem_filter.mp x.property).2
      have yi := (Finset.mem_filter.mp y.property).2
      change x.val.val.2.val/6=k at xi
      change y.val.val.2.val/6=k at yi
      have dx := Nat.mod_add_div x.val.val.2.val 6
      have dy := Nat.mod_add_div y.val.val.2.val 6
      rw [xi] at dx
      rw [yi] at dy
      have xm : x.val.val.2.val%6=x.val.val.2.val-6*k := by omega
      have ym : y.val.val.2.val%6=y.val.val.2.val-6*k := by omega
      change compatible (image x) (image y)=true
      simp only [compatible,image] at h ⊢
      rw [xm,ym,distance_shift (by omega) (by omega)]
      exact h
    simpa [target] using ceiling
  have keyRange : Set.MapsTo key (↑(Finset.univ : Finset C)) (↑(Finset.range (p/6+1))) := by
    intro x _
    apply Finset.mem_range.mpr
    have top:=x.val.2.isLt
    change x.val.2.val/6<p/6+1
    omega
  have sum := Finset.card_eq_sum_card_fiberwise keyRange
  change (Finset.univ : Finset C).card=∑ k∈Finset.range (p/6+1),(group k).card at sum
  have short := Finset.sum_le_sum (s:=Finset.range (p/6+1)) (fun k _=>card k)
  have cBound : Fintype.card C≤4*(p/6+1) := by
    rw [Finset.card_univ] at sum
    simp only [Finset.sum_const_nat (fun _ _=>rfl),Finset.card_range,Nat.mul_comm] at short
    omega
  let X := Σ a : Fin 4,{i : Fin (p+1) // G.Adj (Q.vertex a) (P.vertex i)}
  let swap : X ≃ C :=
    ⟨fun t=>⟨(t.1,t.2.val),t.2.property.symm⟩,fun t=>⟨t.val.1,⟨t.val.2,t.property.symm⟩⟩,
      by rintro ⟨a,i,h⟩;rfl,by rintro ⟨⟨a,i⟩,h⟩;rfl⟩
  have count := Fintype.card_congr swap
  dsimp only [X] at count
  rw [Fintype.card_sigma] at count
  change (∑ a : Fin 4,contacts P (Q.vertex a))=Fintype.card C at count
  omega

#print axioms total
end Erdos556External.Odd22TriangleTiles
