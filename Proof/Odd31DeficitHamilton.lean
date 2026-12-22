module
import all HamiltonConnectedDeficit
import all OddDominantGoodRoutes

namespace Erdos556External.Odd31DeficitHamilton

open RamseyC9 SimpleGraph Finset
open ActualCoreComponents ShortRemainderDense EdgeDeficitBudget
open scoped Classical BigOperators
set_option autoImplicit false

theorem view_orders_of_budget {N : Nat} (G : Graph N) (xs : List (Fin N)) (once : xs.Nodup)
    {δ : Nat} (lo : 1≤δ) (inhabit : 2≤xs.length)
    (minimum : ∀ x∈xs,δ≤G.degreeIn xs x)
    (budget : ∀ r,δ≤r → 2*r≤xs.length → 2*(missing G).edgeCountIn xs<(xs.length-1-r)*r) :
    ∃ room : 2≤Fintype.card {x : Fin N // x∈xs},
      ∀ a b : {x : Fin N // x∈xs}, a≠b →
        Nonempty (HamiltonConnectedOre.HamiltonOrder (View G xs) a b room) := by
  classical
  let U := {x : Fin N // x∈xs}
  let H := View G xs
  let D := missing G
  let J : SimpleGraph U := (InitialCoreConnectivity.actualGraph D).induce {x : Fin N | x∈xs}
  let : DecidableEq U := fun a b=>Classical.propDecidable (a=b)
  let : DecidableRel H.Adj := fun a b=>Classical.propDecidable (H.Adj a b)
  have compare (u v : U) : Hᶜ.Adj u v ↔ J.Adj u v := by
    change (u≠v ∧ ¬G.Adj u.val v.val) ↔ u.val≠v.val ∧ ¬G.Adj u.val v.val
    exact ⟨fun h=>⟨fun e=>h.1 (Subtype.ext e),h.2⟩,
      fun h=>⟨fun e=>h.1 (congrArg Subtype.val e),h.2⟩⟩
  have size : Fintype.card U=xs.length := family_order xs once
  have degree (u : U) : H.degree u=G.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    have ref := family_degree G xs once u
    refine Eq.trans ?_ ref
    exact Fintype.card_congr (Equiv.refl _)
  have degreeJ (u : U) : Hᶜ.degree u=D.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    refine Eq.trans ?_ (family_degree D xs once u)
    apply Fintype.card_congr
    exact ⟨fun v=>⟨v.val,(compare u v.val).mp v.property⟩,
      fun v=>⟨v.val,(compare u v.val).mpr v.property⟩,fun _=>rfl,fun _=>rfl⟩
  have count : 2*Hᶜ.edgeFinset.card=2*D.edgeCountIn xs := by
    rw [←(Hᶜ).sum_degrees_eq_twice_card_edges]
    simp only [degreeJ]
    have changeType := Finset.sum_subtype (F := inferInstanceAs (Fintype U)) xs.toFinset
      (fun u : Fin N=>List.mem_toFinset) (D.degreeIn xs)
    rw [←changeType,List.sum_toFinset _ once]
    exact D.degree_sum xs
  have input (u : U) : δ≤H.degree u := by rw [degree]; exact minimum u.val u.property
  have constraint (r : Nat) (low : δ≤r) (hi : 2*r≤Fintype.card U) :
      2*Hᶜ.edgeFinset.card<(Fintype.card U-1-r)*r := by
    rw [count,size]
    rw [size] at hi
    exact budget r low hi
  have room : 2≤Fintype.card U := by omega
  exact ⟨room,fun a b ne=>HamiltonConnectedDeficit.prescribed H lo room input constraint a b ne⟩

theorem view_orders {N : Nat} (G : Graph N) (xs : List (Fin N)) (once : xs.Nodup)
    (lower : 62≤xs.length) (upper : xs.length≤63)
    (minimum : ∀ x∈xs,3≤G.degreeIn xs x) (budget : (missing G).edgeCountIn xs≤86) :
    ∃ room : 2≤Fintype.card {x : Fin N // x∈xs},
      ∀ a b : {x : Fin N // x∈xs}, a≠b →
        Nonempty (HamiltonConnectedOre.HamiltonOrder (View G xs) a b room) := by
  apply view_orders_of_budget G xs once (by decide : 1≤3) (by omega) minimum
  intro r low hi
  have high : r≤31 := by omega
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem exact_cycle_of_budget {N : Nat} (G : Graph N) (xs : List (Fin N)) (once : xs.Nodup)
    (size : xs.length=63) {δ : Nat} (lo : 1≤δ) (minimum : ∀ x∈xs,δ≤G.degreeIn xs x)
    (budget : ∀ r,δ≤r → 2*r≤xs.length → 2*(missing G).edgeCountIn xs<(xs.length-1-r)*r) :
    ExteriorBlockReduction.ContainsExact G 63 := by
  classical
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil xs (by intro empty; simp [empty] at size)
  obtain ⟨b,hb,ab⟩ : ∃ b∈xs,G.Adj a b := by
    by_contra! absent
    have zero := CutEdgeBudget.degree_zero G xs a absent
    have many := minimum a ha
    omega
  let U := {x : Fin N // x∈xs}
  let first : U := ⟨a,ha⟩
  let last : U := ⟨b,hb⟩
  have ne : first≠last := by
    intro eq
    have same : a=b := congrArg Subtype.val eq
    exact G.loopless a (by simpa only [←same] using ab)
  obtain ⟨room,orders⟩ := view_orders_of_budget G xs once lo (by omega) minimum budget
  obtain ⟨W⟩ := orders first last ne
  have card : Fintype.card U=63 := (family_order xs once).trans size
  let labels (i : Fin 63) : Fin N := (W.vertex (Fin.cast card.symm i)).val
  have injective : Function.Injective labels := by
    intro i j eq
    have same := W.vertex.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card U)=>k.val) same)
  have firstAt : labels 0=a := congrArg Subtype.val W.starts
  have lastAt : labels (Fin.last 62)=b := by
    have eq : Fin.cast card.symm (Fin.last 62)=⟨Fintype.card U-1,by omega⟩ :=
      Fin.ext (by simp;omega)
    unfold labels
    rw [eq,W.ends]
  have steps (i : Fin 62) : G.Adj (labels i.castSucc) (labels i.succ) := by
    have room : i.val+1<Fintype.card U := by rw [card];have := i.isLt;omega
    have past : i.val<Fintype.card U := Nat.lt_of_succ_lt room
    have link := W.edge i.val room
    change G.Adj (W.vertex ⟨i.val,past⟩).val (W.vertex ⟨i.val+1,room⟩).val at link
    exact link
  let P : G.SimplePath 62 a b := ⟨labels,injective,firstAt,lastAt,steps⟩
  let R : G.SimplePath 1 b a := Graph.SimplePath.one (G.symmetric ab)
  apply G.cycle_of_two_paths P R (by decide) (by decide)
  intro i j early late
  have eq : j=0 := Fin.ext (by change j.val<1 at late;change j.val=0;omega)
  subst j
  have same : R.vertex 0=b := R.first
  rw [same]
  intro atB
  have hits := P.injective (atB.trans P.last.symm)
  have value := congrArg Fin.val hits
  change i.val=62 at value
  omega

theorem exact_cycle {N : Nat} (G : Graph N) (xs : List (Fin N)) (once : xs.Nodup)
    (size : xs.length=63) (minimum : ∀ x∈xs,3≤G.degreeIn xs x)
    (budget : (missing G).edgeCountIn xs≤80) : ExteriorBlockReduction.ContainsExact G 63 := by
  apply exact_cycle_of_budget G xs once size (by decide : 1≤3) minimum
  intro r low hi
  have high : r≤31 := by omega
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem exact_cycle_high {N : Nat} (G : Graph N) (xs : List (Fin N)) (once : xs.Nodup)
    (size : xs.length=63) (minimum : ∀ x∈xs,31≤G.degreeIn xs x)
    (budget : (missing G).edgeCountIn xs≤118) : ExteriorBlockReduction.ContainsExact G 63 := by
  apply exact_cycle_of_budget G xs once size (by decide : 1≤31) minimum
  intro r low hi
  have exactR : r=31 := by omega
  subst r
  omega

#print axioms view_orders
#print axioms exact_cycle
end Erdos556External.Odd31DeficitHamilton
