module
public meta import Lean.PrivateName
import all Odd22TriangleTiles

namespace Erdos556External.Odd22CarrierTiles
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
universe u

macro "olderAscending%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddDiagonalGapBudget
    `Erdos556External.OddDiagonalGapBudget.splice))

macro "olderDescending%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd22TriangleTiles
    `Erdos556External.Odd22TriangleTiles.splice_descending))

private def distance (a b : Nat) : Nat := max a b-min a b

private def checkDistance (row col : Nat) : Bool :=
  if col=0 then decide (row≠1) else decide (row≠col ∧ row+1≠col)

private theorem shift {a b low : Nat} (aLo : low≤a) (bLo : low≤b) :
    distance (a-low) (b-low)=distance a b := by
  unfold distance
  rcases le_total a b with order | order
  · rw [max_eq_right (by omega),min_eq_left (by omega),max_eq_right order,min_eq_left order]
    omega
  rw [max_eq_left (by omega),min_eq_right (by omega),max_eq_left order,min_eq_right order]
  omega

private theorem contacts_compatible {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (absent : ¬Extends P)
    (a b : Fin (q+1)) (i j : Fin (p+1))
    (ai : G.Adj (P.vertex i) (Q.vertex a)) (bj : G.Adj (P.vertex j) (Q.vertex b)) :
    checkDistance (distance a.val b.val) (distance i.val j.val)=true := by
  have across {a b : Fin (q+1)} {i j : Fin (p+1)} (early : i.val<j.val)
      (ai : G.Adj (P.vertex i) (Q.vertex a)) (bj : G.Adj (P.vertex j) (Q.vertex b)) :
      distance a.val b.val≠j.val-i.val ∧ distance a.val b.val+1≠j.val-i.val := by
    have none (lo : distance a.val b.val≤ j.val-i.val)
        (hi : j.val-i.val≤distance a.val b.val+1) : False := by
      rcases le_total a.val b.val with order | order
      · simp only [distance,max_eq_right order,min_eq_left order] at lo hi
        exact absent ((olderAscending%) G P Q apart early order lo hi ai bj)
      simp only [distance,max_eq_left order,min_eq_right order] at lo hi
      exact absent ((olderDescending%) G P Q apart early order lo hi ai bj)
    exact ⟨fun h=>none (by omega) (by omega),fun h=>none (by omega) (by omega)⟩
  rcases lt_trichotomy i.val j.val with early|eq|late
  · have x:=across early ai bj
    simpa [checkDistance,distance,max_eq_right early.le,min_eq_left early.le,show j.val-i.val≠0 by omega] using x
  · have same : i=j := Fin.ext eq
    subst j
    suffices distance a.val b.val≠1 by simpa [checkDistance,distance] using (decide_eq_true this)
    intro short
    rcases le_total a.val b.val with ordered|ordered
    · simp [distance,max_eq_right ordered,min_eq_left ordered] at short
      let edgeAt : Fin q := ⟨a.val,by have room:=b.isLt;omega⟩
      have first : edgeAt.castSucc=a := rfl
      have last : edgeAt.succ=b := Fin.ext (by change a.val+1=b.val;omega)
      exact free _ _ _ ai bj (first ▸ last ▸ Q.step edgeAt)
    · simp [distance,max_eq_left ordered,min_eq_right ordered] at short
      let edgeAt : Fin q := ⟨b.val,by have room:=a.isLt;omega⟩
      have first : edgeAt.castSucc=b := rfl
      have last : edgeAt.succ=a := Fin.ext (by change b.val+1=a.val;omega)
      exact free _ _ _ bj ai (first ▸ last ▸ Q.step edgeAt)
  · have x:=across late bj ai
    simpa [checkDistance,distance,max_eq_left late.le,min_eq_right late.le,max_comm,min_comm,
      show i.val-j.val≠0 by omega] using x

private abbrev Cell (w : Nat) := Fin 6 × Fin w

private def compatible {w : Nat} (a b : Cell w) : Bool :=
  checkDistance (distance a.1.val b.1.val) (distance a.2.val b.2.val)

private structure Entry where
  rows : Finset (Fin 6)
  six : Cell 6 → Fin 6
  seven : Cell 7 → Fin 7

private def make (rows : Finset (Fin 6)) (six seven : Array Nat) : Entry :=
  ⟨rows,fun x=>⟨(six[x.1.val*6+x.2.val]?.getD 0)%6,Nat.mod_lt _ (by decide)⟩,
    fun x=>⟨(seven[x.1.val*7+x.2.val]?.getD 0)%7,Nat.mod_lt _ (by decide)⟩⟩

private def entries : List Entry :=
  [
    make {0,1,2,3} #[0,4,4,1,2,2,0,0,1,2,2,3,1,1,0,3,3,5,1,2,3,0,5,4,0,0,0,0,0,0,0,0,0,0,0,0] #[0,4,4,1,2,2,3,0,0,1,2,2,3,6,1,1,0,3,3,5,5,1,2,3,0,6,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    make {0,1,2,4} #[5,4,4,3,3,2,1,4,3,3,2,0,1,1,5,2,0,0,0,0,0,0,0,0,2,2,0,1,5,5,0,0,0,0,0,0] #[1,6,6,2,2,3,4,0,1,6,3,2,2,5,0,0,1,3,4,5,2,0,0,0,0,0,0,0,3,4,4,0,1,1,6,0,0,0,0,0,0,0],
    make {0,1,2,5} #[5,3,3,4,4,2,5,5,3,3,2,2,1,4,5,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,1,1,5] #[6,6,4,4,3,3,2,5,4,4,3,3,2,1,0,5,3,6,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,1,0,0,5,6],
    make {0,1,3,4} #[5,0,0,1,1,3,4,5,0,0,1,1,0,0,0,0,0,0,2,2,3,4,5,0,3,2,2,4,4,5,0,0,0,0,0,0] #[0,2,3,3,4,5,5,0,0,2,3,3,5,1,0,0,0,0,0,0,0,4,4,5,0,1,2,3,4,5,1,1,0,2,2,0,0,0,0,0,0,0],
    make {0,1,3,5} #[4,3,3,2,2,5,4,4,2,2,5,5,0,0,0,0,0,0,2,1,5,4,0,3,0,0,0,0,0,0,5,0,0,1,1,4] #[6,6,3,3,4,4,5,1,6,6,3,3,4,4,0,0,0,0,0,0,0,0,0,1,5,2,2,3,0,0,0,0,0,0,0,5,5,2,0,1,1,6],
    make {0,1,4,5} #[1,0,0,2,2,5,0,0,2,2,5,5,0,0,0,0,0,0,0,0,0,0,0,0,4,4,3,3,1,1,5,4,4,3,3,1] #[2,1,0,0,5,5,6,2,0,0,5,5,6,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,6,3,3,2,1,1,6,4,4,3,3,2,1],
    make {0,2,3,4} #[5,0,0,1,1,4,0,0,0,0,0,0,2,1,5,4,0,3,1,2,2,3,3,0,4,4,2,2,5,5,0,0,0,0,0,0] #[3,2,0,0,5,5,4,0,0,0,0,0,0,0,6,6,3,2,2,0,1,6,5,4,3,1,1,0,5,4,4,1,1,3,2,0,0,0,0,0,0,0],
    make {0,2,3,5} #[2,0,0,4,4,3,0,0,0,0,0,0,5,4,2,3,0,1,4,5,3,2,1,0,0,0,0,0,0,0,3,1,1,5,5,2] #[2,2,0,0,4,4,6,0,0,0,0,0,0,0,3,5,4,2,6,0,1,3,3,5,6,1,1,0,0,0,0,0,0,0,0,6,6,1,3,5,5,2],
    make {0,2,4,5} #[5,0,0,1,1,4,0,0,0,0,0,0,2,1,5,4,0,3,0,0,0,0,0,0,4,4,2,2,5,5,4,3,3,2,2,5] #[4,5,0,0,1,1,6,0,0,0,0,0,0,0,3,3,1,5,5,0,2,0,0,0,0,0,0,0,1,6,6,2,2,4,5,6,6,2,2,3,4,4],
    make {0,3,4,5} #[2,0,0,1,1,5,0,0,0,0,0,0,0,0,0,0,0,0,1,4,5,2,3,0,5,5,3,3,2,2,5,3,3,4,4,2] #[5,5,0,0,1,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,4,3,5,6,0,1,2,2,4,4,5,6,3,3,2,2,4,4,5],
    make {1,2,3,4} #[0,0,0,0,0,0,0,4,4,1,2,2,0,0,1,2,2,3,1,1,0,3,3,5,1,2,3,0,5,4,0,0,0,0,0,0] #[0,0,0,0,0,0,0,0,4,4,1,2,2,3,0,0,1,2,2,3,6,1,1,0,3,3,5,5,1,2,3,0,6,4,5,0,0,0,0,0,0,0],
    make {1,2,3,5} #[0,0,0,0,0,0,5,4,4,3,3,2,1,4,3,3,2,0,1,1,5,2,0,0,0,0,0,0,0,0,2,2,0,1,5,5] #[0,0,0,0,0,0,0,1,6,6,2,2,3,4,0,1,6,3,2,2,5,0,0,1,3,4,5,2,0,0,0,0,0,0,0,3,4,4,0,1,1,6],
    make {1,2,4,5} #[0,0,0,0,0,0,5,0,0,1,1,3,4,5,0,0,1,1,0,0,0,0,0,0,2,2,3,4,5,0,3,2,2,4,4,5] #[0,0,0,0,0,0,0,0,2,3,3,4,5,5,0,0,2,3,3,5,1,0,0,0,0,0,0,0,4,4,5,0,1,2,3,4,5,1,1,0,2,2],
    make {1,3,4,5} #[0,0,0,0,0,0,5,0,0,1,1,4,0,0,0,0,0,0,2,1,5,4,0,3,1,2,2,3,3,0,4,4,2,2,5,5] #[0,0,0,0,0,0,0,3,2,0,0,5,5,4,0,0,0,0,0,0,0,6,6,3,2,2,0,1,6,5,4,3,1,1,0,5,4,4,1,1,3,2],
    make {2,3,4,5} #[0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,1,2,2,0,0,1,2,2,3,1,1,0,3,3,5,1,2,3,0,5,4] #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,1,2,2,3,0,0,1,2,2,3,6,1,1,0,3,3,5,5,1,2,3,0,6,4,5] 
  ]

private def Sound {w k : Nat} (rows : Finset (Fin 6)) (colour : Cell w → Fin k) : Prop :=
  ∀ a b : Cell w,a.1∈rows → b.1∈rows → a≠b → colour a=colour b → compatible a b=false

private instance {w k : Nat} (rows : Finset (Fin 6)) (colour : Cell w → Fin k) :
    Decidable (Sound rows colour) := by unfold Sound;infer_instance

private theorem complete : ∀ S : Finset (Fin 6), S.card=4 → S∈entries.map Entry.rows := by
  decide +kernel

private theorem checks (i : Fin 15) :
    let e := entries.get ⟨i.val,by change i.val<15;exact i.isLt⟩
    Sound e.rows e.six ∧ Sound e.rows e.seven := by
  fin_cases i <;> decide +kernel

private def Partition (w cap : Nat) (rows : Finset (Fin 6)) : Prop :=
  ∃ colour : Cell w → Fin cap, Sound rows colour

private theorem boards (rows : Finset (Fin 6)) (count : rows.card=4) :
    Partition 6 6 rows ∧ Partition 7 7 rows := by
  obtain ⟨e,present,same⟩ := List.mem_map.mp (complete rows count)
  obtain ⟨j,atEntry⟩ := List.mem_iff_get.mp present
  let i : Fin 15 := ⟨j.val,by have h:=j.isLt;change j.val<15 at h;exact h⟩
  have covered := checks i
  change Sound (entries.get j).rows (entries.get j).six ∧
    Sound (entries.get j).rows (entries.get j).seven at covered
  rw [atEntry] at covered
  subst rows
  exact ⟨⟨e.six,covered.1⟩,⟨e.seven,covered.2⟩⟩

private theorem certified {w cap : Nat} (rows : Finset (Fin 6)) (candidate : Finset (Cell w))
    (partition : Partition w cap rows)
    (contained : ∀ a∈candidate,a.1∈rows)
    (pair : ∀ a∈candidate,∀ b∈candidate,a≠b → compatible a b=true) : candidate.card≤cap := by
  classical
  obtain ⟨colour,sound⟩ := partition
  have once : Function.Injective (fun a : candidate=>colour a.val) := by
    intro a b equal
    apply Subtype.ext
    by_contra ne
    have no := sound a.val b.val (contained a.val a.property) (contained b.val b.property) ne equal
    rw [pair a.val a.property b.val b.property ne] at no
    contradiction
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ once

theorem short {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (absent : ¬Extends P)
    (smallQ : q≤5) (low : 11≤p) (high : p≤13)
    (pick : Fin 4→Fin (q+1)) (pickOnce : Function.Injective pick) :
    (∑ a : Fin 4,contacts P (Q.vertex (pick a)))≤p+2 := by
  classical
  let row (a : Fin 4) : Fin 6 := ⟨(pick a).val,by have top:=(pick a).isLt;omega⟩
  have rowOnce : Function.Injective row := fun a b eq=>pickOnce (Fin.ext (congrArg (fun x : Fin 6 => x.val) eq))
  let rows := Finset.univ.image row
  have rowCount : rows.card=4 := by
    simp only [rows,Finset.card_image_of_injective _ rowOnce,Finset.card_univ,Fintype.card_fin]
  obtain ⟨test6,test7⟩ := boards rows rowCount
  let C := {a : Fin 4×Fin (p+1) // G.Adj (P.vertex a.2) (Q.vertex (pick a.1))}
  let group (w lo : Nat) : Finset C := Finset.univ.filter (fun x=>lo≤x.val.2.val ∧ x.val.2.val<lo+w)
  have bound (w cap lo : Nat) (test : Partition w cap rows) :
      (group w lo).card≤cap := by
    let image (x : group w lo) : Cell w :=
      ⟨row x.val.val.1,⟨x.val.val.2.val-lo,by
        have top := (Finset.mem_filter.mp x.property).2
        change lo≤x.val.val.2.val ∧ x.val.val.2.val<lo+w at top
        omega⟩⟩
    have once : Function.Injective image := by
      intro x y eq
      have rowEq := rowOnce (congrArg Prod.fst eq)
      have colEq := congrArg (fun z : Cell w=>z.2.val) eq
      have xx := (Finset.mem_filter.mp x.property).2
      have yy := (Finset.mem_filter.mp y.property).2
      change x.val.val.2.val-lo=y.val.val.2.val-lo at colEq
      change lo≤x.val.val.2.val ∧ x.val.val.2.val<lo+w at xx
      change lo≤y.val.val.2.val ∧ y.val.val.2.val<lo+w at yy
      exact Subtype.ext (Subtype.ext (Prod.ext rowEq (Fin.ext (by omega))))
    let found := Finset.univ.map ⟨image,once⟩
    have counted : found.card≤cap := by
      apply certified rows found test
      · intro a ha
        obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ha
        exact Finset.mem_image.mpr ⟨u.val.val.1,Finset.mem_univ _,rfl⟩
      intro a ha b hb _
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hb
      have xx := (Finset.mem_filter.mp x.property).2
      have yy := (Finset.mem_filter.mp y.property).2
      change lo≤x.val.val.2.val ∧ x.val.val.2.val<lo+w at xx
      change lo≤y.val.val.2.val ∧ y.val.val.2.val<lo+w at yy
      have supported := contacts_compatible G P Q apart free absent _ _ _ _ x.val.property y.val.property
      change compatible (image x) (image y)=true
      simp only [compatible,image,row]
      rw [shift xx.1 yy.1]
      exact supported
    simpa [found] using counted
  have split (w cap : Nat) (range : p<2*w)
      (test : Partition w cap rows) :
      Fintype.card C≤2*cap := by
    have cover : Finset.univ ⊆ group w 0 ∪ group w w := by
      intro x _
      have top:=x.val.2.isLt
      by_cases left : x.val.2.val<w
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          change 0≤x.val.2.val ∧ x.val.2.val<0+w
          omega⟩))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          change w≤x.val.2.val ∧ x.val.2.val<w+w
          omega⟩))
    have all := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ] at all
    have first := bound w cap 0 test
    have last := bound w cap w test
    omega
  let X := Σ a : Fin 4,{i : Fin (p+1) // G.Adj (Q.vertex (pick a)) (P.vertex i)}
  let swap : X ≃ C :=
    ⟨fun t=>⟨(t.1,t.2.val),t.2.property.symm⟩,fun t=>⟨t.val.1,⟨t.val.2,t.property.symm⟩⟩,
      by rintro ⟨a,i,h⟩;rfl,by rintro ⟨⟨a,i⟩,h⟩;rfl⟩
  have count := Fintype.card_congr swap
  dsimp only [X] at count
  rw [Fintype.card_sigma] at count
  change (∑ a : Fin 4,contacts P (Q.vertex (pick a)))=Fintype.card C at count
  by_cases first : p=11
  · have proof := split 6 6 (by omega) test6
    omega
  have proof := split 7 7 (by omega) test7
  omega

#print axioms short
end Erdos556External.Odd22CarrierTiles
