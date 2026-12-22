module
import all C24WindowPacking
import all ShortSeparatedFan

namespace Erdos556External.C24InteriorFan
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
open ShortExteriorSplice (ExtendsBy)
open scoped BigOperators
set_option autoImplicit false
universe u

private theorem near_forbidden {V : Type u} {p gain radius : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (a b : Outside P) (i j : Fin (p+1)) (different : i≠j)
    (bound1 : j.val ≤ i.val+radius+1) (bound2 : i.val ≤ j.val+radius+1)
    (lengthBound : radius+1 ≤ gain) (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (close : (GraphPathComponents.outsideGraph G P).dist a b=radius)
    (first : G.Adj (P.vertex i) a.val) (second : G.Adj (P.vertex j) b.val) :
    ExtendsBy P gain := by
  let H := GraphPathComponents.outsideGraph G P
  have notEqual : i.val≠j.val := fun h=>different (Fin.ext h)
  by_cases order : i.val < j.val
  · obtain ⟨W,len⟩ := (connected a b).exists_walk_length_eq_dist
    change W.length=H.dist a b at len
    change H.dist a b=radius at close
    exact ShortExteriorSplice.insert_between G P i j order W
      (by omega) (by omega) (W.isPath_of_length_eq_dist len) first second.symm
  obtain ⟨W,len⟩ := (connected b a).exists_walk_length_eq_dist
  have short : H.dist b a=radius := by rw [SimpleGraph.dist_comm]; exact close
  change W.length=H.dist b a at len
  exact ShortExteriorSplice.insert_between G P j i (by omega) W
    (by omega) (by omega) (W.isPath_of_length_eq_dist len) second first.symm

theorem cap {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (short : p=14 ∨ p=15) (stock : 17 ≤ δ)
    (minimum : ∀ x,δ ≤ degree G.Adj x)
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (absent : ¬ExtendsBy P (23-p))
    (room : Nat.card (Outside P) < 4*(δ-(p+2)/2+1)+(if p=14 then 10 else 9))
    (i : Nat) (lo : 1 ≤ i) (hi : i+3 ≤ p) :
    Nat.card {z : Outside P // G.Adj (P.vertex ⟨i,by omega⟩) z.val ∧
      G.Adj (P.vertex ⟨i+2,by omega⟩) z.val}≤1 := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let D := δ-(p+2)/2
  let gain := 23-p
  let I : Fin (p+1) := ⟨i,by omega⟩
  let J : Fin (p+1) := ⟨i+2,by omega⟩
  let Fan := {z : Outside P // G.Adj (P.vertex I) z.val ∧ G.Adj (P.vertex J) z.val}
  change Nat.card Fan ≤ 1
  by_contra! large
  have pair : ∃ a b : Fan,a≠b := by
    by_contra! same
    have paid := Fintype.card_le_of_injective (fun _ : Fan=>()) (fun _ _ _=>same _ _)
    rw [show Fintype.card Unit=1 by decide] at paid
    rw [Nat.card_eq_fintype_card] at large
    omega
  obtain ⟨a,b,distinct⟩ := pair
  obtain ⟨W,len⟩ := (connected a.val b.val).exists_walk_length_eq_dist
  have exactLen : W.length=H.dist a.val b.val := len
  have iPos : I.val=i := rfl
  have jPos : J.val=i+2 := rfl
  have gap : gain+1 ≤ W.length := by
    by_contra! small
    have positive : 1 ≤ W.length := by
      by_contra! zero
      exact distinct (Subtype.ext (W.eq_of_length_eq_zero (by omega)))
    exact absent (ShortExteriorSplice.insert_between G P I J (by omega) W (by omega)
      (by omega) (W.isPath_of_length_eq_dist len) a.property.1 b.property.2.symm)
  let h := if p=14 then 4 else 3
  let k := if p=14 then 7 else 6
  let limit := if p=14 then 2 else 3
  have firstGood : 3 ≤ h ∧ h+1 ≤ gain := by
    rcases short with rfl|rfl <;> decide
  have lastGood : h+3 ≤ k ∧ k+3 ≤ gain+1 ∧ k+1 ≤ gain := by
    rcases short with rfl|rfl <;> decide
  let z := W.getVert h
  let t := W.getVert k
  have ah : H.dist a.val z=h := ShortSeparatedFan.on_geodesic W len h (by omega)
  have ak : H.dist a.val t=k := ShortSeparatedFan.on_geodesic W len k (by omega)
  have zt : 3 ≤ H.dist z t := by
    have count := ShortOutsidePacking.triangle (connected a.val z) (connected z t)
    change H.dist a.val t ≤ H.dist a.val z+H.dist z t at count
    omega
  have zb : 3 ≤ H.dist z b.val := by
    have count := ShortOutsidePacking.triangle (connected a.val z) (connected z b.val)
    change H.dist a.val b.val ≤ H.dist a.val z+H.dist z b.val at count
    omega
  have tb : 3 ≤ H.dist t b.val := by
    have count := ShortOutsidePacking.triangle (connected a.val t) (connected t b.val)
    change H.dist a.val b.val ≤ H.dist a.val t+H.dist t b.val at count
    omega
  have noExtends : ¬Extends P := by
    rintro ⟨d,positive,small,Q,first,last⟩
    have limit : d ≤ gain := by rcases short with rfl|rfl <;> omega
    exact absent ⟨d,positive,limit,Q,first,last⟩
  have disjoint_contacts (z : Outside P) (j k : Fin (p+1)) (step : j.val+1=k.val)
      (left : G.Adj z.val (P.vertex j)) (right : G.Adj z.val (P.vertex k)) : False :=
    noExtends (CommonNeighborExtension.consecutive (fun _ _ adj=>adj.symm) P z.val z.property
      j k step left right)
  have band_forbidden (q : Outside P) (radius : Nat) (radPos : 3 ≤ radius) (radMax : radius+1 ≤ gain)
      (near : H.dist a.val q=radius) (j : Fin (p+1)) (hit : G.Adj q.val (P.vertex j)) :
      j.val+(radius+1) < i ∨ i+2+(radius+1) < j.val := by
    by_contra! inside
    by_cases hji : j=I
    · have ne : J≠j := by rw [hji]; intro eq; have diff:=congrArg Fin.val eq; omega
      exact absent (near_forbidden G P a.val q J j ne (by omega) (by omega) radMax
        connected near a.property.2 hit.symm)
    by_cases left : j.val ≤ i+radius+1
    · exact absent (near_forbidden G P a.val q I j (fun eq=>hji eq.symm)
        (by omega) (by omega) radMax connected near a.property.1 hit.symm)
    have ne : J≠j := by intro eq; have diff:=congrArg Fin.val eq; omega
    exact absent (near_forbidden G P a.val q J j ne (by omega) (by omega) radMax
      connected near a.property.2 hit.symm)
  have budgetH : (p=14 ∧ (h+1=5 ∨ h+1=8)) ∨ (p=15 ∧ (h+1=4 ∨ h+1=7)) := by
    rcases short with rfl|rfl <;> decide
  have budgetK : (p=14 ∧ (k+1=5 ∨ k+1=8)) ∨ (p=15 ∧ (k+1=4 ∨ k+1=7)) := by
    rcases short with rfl|rfl <;> decide
  have zContact := C24WindowPacking.outside_band short lo hi budgetH
    (G.Adj z.val ∘ P.vertex) (disjoint_contacts z)
    (band_forbidden z h firstGood.1 firstGood.2 ah)
  have tContact := C24WindowPacking.outside_band short lo hi budgetK
    (G.Adj t.val ∘ P.vertex) (disjoint_contacts t)
    (band_forbidden t k (by omega) lastGood.2.2 ak)
  rw [Nat.card_eq_fintype_card] at zContact tContact
  have zCount : PathDoubleSweep.contacts P z.val ≤ 4 := by
    rcases short with rfl|rfl <;> exact zContact
  have tCount : PathDoubleSweep.contacts P t.val ≤ limit := by
    rcases short with rfl|rfl <;> exact tContact
  have exteriorMin (v : Outside P) (n : Nat) (score : PathDoubleSweep.contacts P v.val ≤ n) :
      δ-n ≤ degree H.Adj v := by
    have total := degree_split P v.val
    have data := minimum v.val
    change δ-n ≤ outsideContacts P v.val
    omega
  have ordinaryMin (v : Outside P) : D ≤ degree H.Adj v := by
    have sparse := BicycleLengthBound.contacts_sparse G P noExtends v.val v.property
    exact exteriorMin _ _ (by omega)
  let center (m : Fin 4) : Outside P :=
    if m=0 then a.val else if m=1 then z else if m=2 then t else b.val
  let degreeCap (m : Fin 4) : Nat := if m=1 then δ-4 else if m=2 then δ-limit else D
  have lower : ∀ m,degreeCap m ≤ degree H.Adj (center m) := by
    intro m
    fin_cases m
    · exact ordinaryMin _
    · exact exteriorMin _ _ zCount
    · exact exteriorMin _ _ tCount
    exact ordinaryMin _
  have az : 3 ≤ H.dist a.val z := by omega
  have atT : 3 ≤ H.dist a.val t := by omega
  have ab : 3 ≤ H.dist a.val b.val := by omega
  have separate : ∀ m n,m≠n → 3 ≤ H.dist (center m) (center n) := by
    intro m n diff
    fin_cases m <;> fin_cases n <;> first
    | exact (diff rfl).elim
    | exact az
    | exact atT
    | exact ab
    | exact zt
    | exact zb
    | exact tb
    | exact (SimpleGraph.dist_comm ▸ az)
    | exact (SimpleGraph.dist_comm ▸ atT)
    | exact (SimpleGraph.dist_comm ▸ ab)
    | exact (SimpleGraph.dist_comm ▸ zt)
    | exact (SimpleGraph.dist_comm ▸ zb)
    | exact (SimpleGraph.dist_comm ▸ tb)
  have total := C24WindowPacking.weighted H center degreeCap lower separate
  have sum : (∑ m : Fin 4,(degreeCap m+1)) =
      2*(D+1)+(δ-4+1)+(δ-limit+1) := by
    rw [show (Finset.univ : Finset (Fin 4))={0,1,2,3} by decide,
      Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),
      Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),
      Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))), Finset.sum_singleton]
    norm_num [degreeCap]
    omega
  rw [sum] at total
  rw [Nat.card_eq_fintype_card] at room
  rcases short with rfl|rfl
  · dsimp [limit,D] at total room
    omega
  dsimp [limit,D] at total room
  omega

#print axioms cap
end Erdos556External.C24InteriorFan
