module
import all C13Order48ShoreSaving

/-! At the limiting common-neighbour margin, a middle helper with one
fewer missing edge gives the two internal gaps of an eight-edge return. -/
namespace Erdos556External.C13Order49ImprovedShore

open RamseyC9 C13BipartiteDefects
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Routes {m : Nat} (H : Graph m) (U : Finset (Fin m)) : Prop :=
  ∀ x∈U,∀ y∈U,x≠y → ∀ l,4≤l → l≤8 → l%2=0 → Nonempty (H.SimplePath l x y)

def saving (a b d f : Nat) : Nat :=
  if d/(f+1)+5≤a ∧ 2*f+3≤b ∧
      (b=2*f+3→0<f ∧ d/f+3≤a) then a-d/(b-f-1)-1 else 0

private theorem from_helper {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (A U : Finset (Fin m)) (aSide : A⊆side part c) (uSide : U⊆side part c)
    (f : Nat) (margin : 2*f+3≤(side part (!c)).card) (helpers : 5≤A.card)
    (defect : ∀ x∈A,(defects H part c x).card≤f)
    (ends : ∀ x∈U,f+2≤H.degreeIn (sideList part (!c)) x)
    (middle : ∀ x y,∃ v∈A,v≠x ∧ v≠y ∧
      (side part (!c)).card+4≤2*(side part (!c)).card-f-(defects H part c v).card) :
    Routes H U := by
  classical
  intro x hx y hy xy l lower upper even
  let b := (side part (!c)).card
  let S := (A.erase x).erase y
  have leftStock := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) A x
  have rightStock := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A.erase x) y
  have stock : 3≤S.card := by dsimp [S];omega
  have hS (v : Fin m) (hv : v∈S) : v∈A ∧ v≠x ∧ v≠y := by
    obtain ⟨neY,hx'⟩ := Finset.mem_erase.mp hv
    obtain ⟨neX,atA⟩ := Finset.mem_erase.mp hx'
    exact ⟨atA,neX,neY⟩
  have deg (v : Fin m) (hv : v∈A) : b≤H.degreeIn (sideList part (!c)) v+f := by
    have exact := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c v
    have bound := defect v hv
    omega
  have left := ends x hx
  have right := ends y hy
  have possibilities : l=4 ∨ l=6 ∨ l=8 := by omega
  rcases possibilities with rfl|rfl|rfl
  · exact C13TerminalEvenRoutes.from_shore_pool H part c 1 (by decide) x y (uSide hx) (uSide hy) xy S
      (by omega) (fun v hv=>aSide (hS v hv).1) (fun v hv=>(hS v hv).2)
      (fun v hv=>by have := deg v (hS v hv).1;omega)
      (fun v hv=>by have := deg v (hS v hv).1;omega)
      (fun u hu v hv=>by have := deg u (hS u hu).1;have := deg v (hS v hv).1;omega)
  · exact C13TerminalEvenRoutes.from_shore_pool H part c 2 (by decide) x y (uSide hx) (uSide hy) xy S
      (by omega) (fun v hv=>aSide (hS v hv).1) (fun v hv=>(hS v hv).2)
      (fun v hv=>by have := deg v (hS v hv).1;omega)
      (fun v hv=>by have := deg v (hS v hv).1;omega)
      (fun u hu v hv=>by have := deg u (hS u hu).1;have := deg v (hS v hv).1;omega)
  obtain ⟨v,vA,vX,vY,good⟩ := middle x y
  have vS : v∈S := Finset.mem_erase.mpr ⟨vY,Finset.mem_erase.mpr ⟨vX,vA⟩⟩
  have others : 1<(S.erase v).card := by rw [Finset.card_erase_of_mem vS];omega
  obtain ⟨u,hu,w,hw,uw⟩ := Finset.one_lt_card.mp others
  obtain ⟨uv,uS⟩ := Finset.mem_erase.mp hu
  obtain ⟨wv,wS⟩ := Finset.mem_erase.mp hw
  obtain ⟨uA,ux,uy⟩ := hS u uS
  obtain ⟨wA,wx,wy⟩ := hS w wS
  let labels : Fin 5→Fin m := ![x,u,v,w,y]
  have one : Function.Injective labels := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [labels]
  have inSide (i : Fin 5) : labels i∈side part c := by
    fin_cases i
    · exact uSide hx
    · exact aSide uA
    · exact aSide vA
    · exact aSide wA
    exact uSide hy
  have degU := deg u uA
  have degW := deg w wA
  have vBill := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c v
  have degV : b+f+4≤H.degreeIn (sideList part (!c)) v+b := by
    change b+4≤2*b-f-(defects H part c v).card at good
    change _+_=b at vBill
    omega
  apply C13TerminalEvenRoutes.actual_from_degree_sums H part c (k:=4) (by decide) labels one inSide
  intro i
  fin_cases i
  · change b+2≤H.degreeIn (sideList part (!c)) x+H.degreeIn (sideList part (!c)) u
    omega
  · change b+4≤H.degreeIn (sideList part (!c)) u+H.degreeIn (sideList part (!c)) v
    omega
  · change b+4≤H.degreeIn (sideList part (!c)) v+H.degreeIn (sideList part (!c)) w
    omega
  change b+2≤H.degreeIn (sideList part (!c)) w+H.degreeIn (sideList part (!c)) y
  omega

theorem select {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool) (d f : Nat)
    (bill : (∑ x∈side part c,(defects H part c x).card)≤d) :
    ∃ U : Finset (Fin m),U⊆side part c ∧ Routes H U ∧
      saving (side part c).card (side part (!c)).card d f≤U.card-1 := by
  classical
  let S := side part c
  let a := S.card
  let b := (side part (!c)).card
  by_cases fit : d/(f+1)+5≤a ∧ 2*f+3≤b ∧ (b=2*f+3→0<f ∧ d/f+3≤a)
  · let A := S.filter (fun x=>(defects H part c x).card≤f)
    let U := C13TerminalMarking.retained H part c (f+2)
    let D := C13TerminalMarking.weak H part c (f+2)
    have stockAt (f' demand : Nat) (fits : d/(f'+1)+demand≤a) :
        demand≤(S.filter (fun x=>(defects H part c x).card≤f')).card := by
      let A' := S.filter (fun x=>(defects H part c x).card≤f')
      let L := S\A'
      have each (v : Fin m) (hv : v∈L) : f'+1≤(defects H part c v).card := by
        obtain ⟨vS,absent⟩ := Finset.mem_sdiff.mp hv
        by_contra! few
        exact absent (Finset.mem_filter.mpr ⟨vS,by omega⟩)
      have paid := Finset.sum_le_sum each
      rw [Finset.sum_const,Nat.nsmul_eq_mul] at paid
      have total := (paid.trans (Finset.sum_le_sum_of_subset (f:=fun x=>(defects H part c x).card)
        (Finset.sdiff_subset : L⊆S))).trans bill
      have loss : L.card≤d/(f'+1) := (Nat.le_div_iff_mul_le (by omega)).mpr total
      have count := Finset.card_sdiff_of_subset (Finset.filter_subset _ _ : A'⊆S)
      change L.card=a-A'.card at count
      have upper : A'.card≤a := Finset.card_le_card (Finset.filter_subset _ _)
      change demand≤A'.card
      omega
    have room : 5≤A.card := stockAt f 5 fit.1
    have USub : U⊆S := Finset.filter_subset _ _
    have low (v : Fin m) (hv : v∈D) : b-f-1≤(defects H part c v).card := by
      have d := (Finset.mem_filter.mp hv).2
      have row := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c v
      change _+_=b at row
      omega
    have paid := Finset.sum_le_sum low
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at paid
    have total := (paid.trans (Finset.sum_le_sum_of_subset (f:=fun x=>(defects H part c x).card)
      (Finset.filter_subset _ _ : D⊆S))).trans bill
    have limit : D.card≤d/(b-f-1) := (Nat.le_div_iff_mul_le (by omega)).mpr total
    have uCount : U.card=a-D.card := C13TerminalMarking.retained_card H part c (f+2)
    refine ⟨U,USub,?_ ,?_⟩
    · apply from_helper H part c A U (Finset.filter_subset _ _) USub f fit.2.1 room
        (fun x hx=>(Finset.mem_filter.mp hx).2) (fun x hx=>(Finset.mem_filter.mp hx).2)
      intro x y
      have fresh {V : Finset (Fin m)} (many : 3≤V.card) :
          ∃ v∈V,v≠x ∧ v≠y := by
        have one := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) V x
        have two := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (V.erase x) y
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<((V.erase x).erase y).card)
        obtain ⟨vy,previous⟩ := Finset.mem_erase.mp hv
        obtain ⟨vx,inside⟩ := Finset.mem_erase.mp previous
        exact ⟨v,inside,vx,vy⟩
      by_cases edge : b=2*f+3
      · obtain ⟨positive,better⟩ := fit.2.2 edge
        let B := S.filter (fun x=>(defects H part c x).card≤f-1)
        have countB : 3≤B.card := stockAt (f-1) 3 (by rwa [show f-1+1=f by omega])
        obtain ⟨v,hv,vx,vy⟩ := fresh countB
        obtain ⟨vS,vStrong⟩ := Finset.mem_filter.mp hv
        exact ⟨v,Finset.mem_filter.mpr ⟨vS,by omega⟩,vx,vy,by change b+4≤_;omega⟩
      obtain ⟨v,hv,vx,vy⟩ := fresh (V:=A) (by omega)
      have basic := (Finset.mem_filter.mp hv).2
      exact ⟨v,hv,vx,vy,by change b+4≤_;omega⟩
    unfold saving
    rw [ite_eq_left fit,uCount]
    change a-d/(b-f-1)-1≤a-D.card-1
    omega
  refine ⟨∅,Finset.empty_subset _,(fun _ hx=>False.elim (Finset.notMem_empty _ hx)),?_⟩
  unfold saving
  rw [ite_eq_right fit]
  exact Nat.zero_le _

#print axioms select
end Erdos556External.C13Order49ImprovedShore
