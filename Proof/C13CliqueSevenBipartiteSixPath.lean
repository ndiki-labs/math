module
public meta import Lean.PrivateName
import all C13BipartiteFivePath

/-! Christian Hissibini, private. Two endpoints of sufficient degree
on the same shore of a dense bipartite cut admit a prescribed path of six edges. -/
namespace Erdos556External.C13CliqueSevenBipartiteSixPath

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "c13HighNeighbor%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteFivePath
    `Erdos556External.C13BipartiteFivePath.high_neighbor))

macro "c13DefectRow%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects
    `Erdos556External.C13BipartiteDefects.row_total))

noncomputable def deficit {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) : Nat :=
  (side part c).card*(side part (!c)).card-G.edgeCount

def badLeft (b D : Nat) : Nat := D/((b-3)/2+1)

def badRight (a s D : Nat) : Nat := D/(a-s-3)

private theorem defect_total {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j) (c : Bool) :
    (∑ i∈side part c,(defects G part c i).card)=deficit G part c := by
  have total := oriented G part proper c
  unfold deficit
  omega

private theorem many_defects {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j) (c : Bool)
    (Q : Finset (Fin n)) (inside : Q⊆side part c)
    (d : Nat) (point : ∀ z∈Q,d≤(defects G part c z).card) : Q.card*d≤deficit G part c := by
  have pay := Finset.sum_le_sum (s:=Q) point
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at pay
  have sum := Finset.sum_le_sum_of_subset (f:=fun x=>(defects G part c x).card) inside
  rw [defect_total G part proper c] at sum
  exact pay.trans sum

theorem path_six {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j) (c : Bool) (x y : Fin n)
    (xl : x∈side part c) (yl : y∈side part c) (distinct : x≠y)
    (three : 3≤(side part (!c)).card) :
    let a := (side part c).card
    let b := (side part (!c)).card
    let D := deficit G part c
    let s := badLeft b D
    let t := badRight a s D
    s+4≤a →
    t+2≤G.degreeIn (sideList part (!c)) x →
    t+2≤G.degreeIn (sideList part (!c)) y →
    Nonempty (G.SimplePath 6 x y) := by
  classical
  intro a b D s t roomy dx dy
  let q := (b-3)/2
  let Bad := (side part c).filter (fun z=>q < (defects G part c z).card)
  have badCap : Bad.card≤s := by
    have tall := many_defects G part proper c Bad (Finset.filter_subset _ _) (q+1)
      (fun z hz=>Nat.succ_le_of_lt (Finset.mem_filter.mp hz).2)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q+1)).mpr tall
  have step : 0 < a-s-3 := by omega
  have limit : D < (t+1)*(a-s-3) := by
    by_contra! cap
    have wrong := (Nat.le_div_iff_mul_le step).mpr cap
    change t+1≤t at wrong
    omega
  have floor := oriented G part proper c
  have needed : a*b<G.edgeCount+((t+2)-1)*(a-((s+4)-1)) := by
    have hD : a*b=G.edgeCount+D := by
      change G.edgeCount+_ = a*b at floor
      have dEq : D=a*b-G.edgeCount := rfl
      omega
    rw [hD,show t+2-1=t+1 by omega,show a-(s+4-1)=a-s-3 by omega]
    omega
  obtain ⟨r1,r1Mem,r1Degree⟩ :=
    (c13HighNeighbor%) G part proper c x x (s+4) (t+2) dx needed
  obtain ⟨r2,r2Mem,r2Degree⟩ :=
    (c13HighNeighbor%) G part proper c y r1 (s+4) (t+2) dy needed
  have r1R := (neighbors_spec.mp (Finset.mem_erase.mp r1Mem).2).1
  have r2R := (neighbors_spec.mp (Finset.mem_erase.mp r2Mem).2).1
  have r12 : r1≠r2 := (Finset.mem_erase.mp r2Mem).1.symm
  let pool (r : Fin n) := neighbors G part (!c) r \ (Bad∪{x,y})
  have by_erasing (r : Fin n) (enough : s+4≤G.degreeIn (sideList part c) r) :
      2≤(pool r).card := by
    let N := neighbors G part (!c) r
    let remove := Bad∪({x,y} : Finset (Fin n))
    have enoughN : s+4≤N.card := by
      rw [neighbors_card,Bool.not_not]
      exact enough
    have pairCap : ({x,y} : Finset (Fin n)).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
    have removeCap := Finset.card_union_le Bad ({x,y} : Finset (Fin n))
    have cardSmall := Finset.card_le_card (Finset.inter_subset_right : N∩remove⊆remove)
    have divide : (N∩remove)∪(N\remove)=N := by
      ext z
      simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
      tauto
    have apart : Disjoint (N∩remove) (N\remove) := Finset.disjoint_left.mpr
      (fun _ inside outside=>(Finset.mem_sdiff.mp outside).2 (Finset.mem_inter.mp inside).2)
    have eq := Finset.card_union_of_disjoint apart
    rw [divide] at eq
    change (N\remove).card≥2
    change remove.card≤Bad.card+({x,y} : Finset (Fin n)).card at removeCap
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(pool r1).card by have := by_erasing r1 r1Degree;omega)
  obtain ⟨v,hv,vu⟩ := Finset.exists_mem_ne
    (show 1<(pool r2).card by have := by_erasing r2 r2Degree;omega) u
  have facts {r z : Fin n} (hz : z∈pool r) :
      z∈side part c ∧ G.Adj r z ∧ z≠x ∧ z≠y ∧ (defects G part c z).card≤q := by
    obtain ⟨joined,notRemoved⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨sideZ,edge⟩ := neighbors_spec.mp joined
    have left : z∈side part c := by simpa only [Bool.not_not] using sideZ
    have awayx : z≠x := fun same=>notRemoved (Finset.mem_union_right _ (by simp [same]))
    have awayy : z≠y := fun same=>notRemoved (Finset.mem_union_right _ (by simp [same]))
    have few : ¬q < (defects G part c z).card :=
      fun big=>notRemoved (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨left,big⟩))
    exact ⟨left,edge,awayx,awayy,by omega⟩
  obtain ⟨ul,r1u,ux,uy,uMissing⟩ := facts hu
  obtain ⟨vl,r2v,vx,vy,vMissing⟩ := facts hv
  let shared := (neighbors G part c u)∩(neighbors G part c v)
  have share : 3≤shared.card := by
    have nU := (c13DefectRow%) G part c u
    have nV := (c13DefectRow%) G part c v
    rw [←neighbors_card] at nU nV
    have bag := Finset.card_union_add_card_inter (neighbors G part c u) (neighbors G part c v)
    have incl : (neighbors G part c u)∪(neighbors G part c v)⊆side part (!c) :=
      Finset.union_subset (fun _ h=>(neighbors_spec.mp h).1) (fun _ h=>(neighbors_spec.mp h).1)
    have room := Finset.card_le_card incl
    change (neighbors G part c u).card+(defects G part c u).card=b at nU
    change (neighbors G part c v).card+(defects G part c v).card=b at nV
    change _+shared.card=_ at bag
    change _≤b at room
    change 3≤b at three
    have qEq : q=(b-3)/2 := rfl
    omega
  have pairCap : ({r1,r2} : Finset (Fin n)).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨w,hw,free⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({r1,r2} : Finset (Fin n)).card < shared.card by omega)
  have wu := neighbors_spec.mp (Finset.mem_inter.mp hw).1
  have wv := neighbors_spec.mp (Finset.mem_inter.mp hw).2
  have wr1 : w≠r1 := fun h=>free (by simp [h])
  have wr2 : w≠r2 := fun h=>free (by simp [h])
  have different {a b : Fin n} (left : a∈side part c) (right : b∈side part (!c)) : a≠b := by
    intro e
    have eq := ((member part c a).mp left).symm.trans (e ▸ (member part (!c) b).mp right)
    cases c <;> cases eq
  let word : Fin 7→Fin n := ![x,r1,u,w,v,r2,y]
  have once : Function.Injective word := by
    have x1 := different xl r1R
    have xw := different xl wu.1
    have x2 := different xl r2R
    have u1 := different ul r1R
    have uw := different ul wu.1
    have u2 := different ul r2R
    have v1 := different vl r1R
    have vw := different vl wu.1
    have v2 := different vl r2R
    have y1 := different yl r1R
    have yw := different yl wu.1
    have y2 := different yl r2R
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [word] at eq ⊢ <;> omega
  refine ⟨⟨word,once,rfl,rfl,?_⟩⟩
  intro i
  fin_cases i
  · exact (neighbors_spec.mp (Finset.mem_erase.mp r1Mem).2).2
  · exact r1u
  · exact wu.2
  · exact G.symmetric wv.2
  · exact G.symmetric r2v
  exact G.symmetric (neighbors_spec.mp (Finset.mem_erase.mp r2Mem).2).2

theorem marked_cap {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j) (c : Bool) (M : Finset (Fin n))
    (onSide : M⊆side part c)
    (noSix : ∀ x∈M,∀ y∈M,x≠y→¬Nonempty (G.SimplePath 6 x y)) :
    let a := (side part c).card
    let b := (side part (!c)).card
    let D := deficit G part c
    let s := badLeft b D
    let t := badRight a s D
    M.card≤ if min a b < 3 ∨ a < s+4 ∨ b≤t+1 then a
      else min a (1+D/(b-t-1)) := by
  classical
  intro a b D s t
  have aCap : M.card≤a := Finset.card_le_card onSide
  split
  · exact aCap
  rename_i active
  apply le_min aCap
  have room : s+4≤a := by omega
  have floor : 3≤b := by have h := min_le_right a b;omega
  have positive : 0 < b-t-1 := by omega
  let High := M.filter (fun z=>t+2≤G.degreeIn (sideList part (!c)) z)
  let Low := M \ High
  have highInside : High⊆M := Finset.filter_subset _ _
  have highCap : High.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xM,dx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yM,dy⟩ := Finset.mem_filter.mp hy
    by_contra! different
    exact noSix x xM y yM different
      (path_six G part proper c x y (onSide xM) (onSide yM) different floor room dx dy)
  have lowPoint (z : Fin n) (hz : z∈Low) : b-t-1≤(defects G part c z).card := by
    obtain ⟨inM,notHigh⟩ := Finset.mem_sdiff.mp hz
    have low : ¬t+2≤G.degreeIn (sideList part (!c)) z := fun fit=>notHigh (Finset.mem_filter.mpr ⟨inM,fit⟩)
    have total := (c13DefectRow%) G part c z
    change _+_ = b at total
    omega
  have included : Low⊆side part c := (Finset.sdiff_subset : Low⊆M).trans onSide
  have estimate := many_defects G part proper c Low included (b-t-1) lowPoint
  have lowCap : Low.card≤D/(b-t-1) := (Nat.le_div_iff_mul_le positive).mpr estimate
  have cover : High∪Low=M := Finset.union_sdiff_of_subset highInside
  have apart : Disjoint High Low := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have eq := Finset.card_union_of_disjoint apart
  rw [cover] at eq
  omega

#print axioms path_six
#print axioms marked_cap
end Erdos556External.C13CliqueSevenBipartiteSixPath
