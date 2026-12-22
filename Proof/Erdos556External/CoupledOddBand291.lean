module
import all Erdos556External.ActualCoupledWindows291
import all Erdos556External.CoupledSeededReturn291
import all Erdos556External.CoupledAbsentReturn291
import all Erdos556External.LowerCoupledOddBand701

/-! Private selected R70 root, Christian Hissibini. DRAFT until all kernel,
independent replay/type/axiom and native admission gates have passed.
r85 coupled orders291..700, then the already qualified odd tail>=1403.
No graph, path, J, reserve, profile, seed or stability premise is supplied
to ramsey_m. Initial B is recruited only in the weighted absent-seed
branch that consumes it. No closure claim follows merely from this source.
-/
namespace Erdos556External.CoupledOddBand291
open Erdos556 FanPathReturns ActualFullClasses CoupledWindowRounds291 CoupledFirstWindow291
open BipartiteLayerTransport DominantBudgetRecruitment CoupledAdaptiveFrame291
open CoupledRecruitmentProfiles291 (g)
open ActualCoupledFactory291 (numberSide)
open ActualCoupledWindows291 (realSide number_real)
set_option autoImplicit false
set_option maxRecDepth 16384

theorem ramsey_m {m : Nat} (lower : 291≤m) (upper : m≤700) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour symmetric
  by_contra cycleFree
  obtain ⟨F,frame,first,factory,⟨data⟩⟩:=ActualCoupledWindows291.recruit lower upper colour symmetric cycleFree
  let p:=(outer F).length
  let supports:=fun numeric=>frame.clean (realSide first numeric)
  let C:=data.context
  have guards:=CoupledReturnProfiles291.valid lower upper
    (CoupledRecruitmentProfiles291.actual_admissible lower upper F)
  have eight : 8≤g m p := by
    have small : 6≤CoupledReturnProfiles291.order m p (CoupledReturnProfiles291.initial m p) 2:=(guards.2.2.1.1).1
    have upperOrder : CoupledReturnProfiles291.order m p (CoupledReturnProfiles291.initial m p) 2≤g m p-2:=Nat.min_le_left _ _
    omega
  have different : factory.spine.chosen≠data.other := by
    rcases data.choice with ⟨hc,ho⟩|⟨hc,ho⟩
    · simpa only [hc,ho] using F.rg
    · simpa only [hc,ho] using Ne.symm F.rg
  have cliqueCap : ∀ side (xs : List (Fin (8*m+1))) c,c=factory.spine.chosen ∨ c=data.other →
      xs.Nodup → xs⊆supports side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=c) → xs.length≤(9*m+4)/5 := by
    intro side xs c choice distinct inside clique
    have sourceChoice : c=F.red ∨ c=F.green := by
      rcases data.choice with ⟨hc,ho⟩|⟨hc,ho⟩
      · simpa only [hc,ho] using choice
      · simpa only [hc,ho] using choice.symm
    have bound:=factory.spine.cliqueBound (realSide first side) xs c sourceChoice distinct inside clique
    change xs.length<(9*m+4)/5+1 at bound
    omega
  by_cases redSeed : ∃ side,AbsentSeedStructure.Seed colour data.other
      (lowContacts colour factory.spine.chosen factory.spine.W 3 (supports side)) (supports side)
  · by_cases greenSeed : ∃ side,AbsentSeedStructure.Seed colour factory.spine.chosen
        (lowContacts colour data.other factory.spine.W 2 (supports side)) (supports side)
    · exact cycleFree (CoupledSeededReturn291.close_if_both_seeds C different eight data.rounds guards.2.2.2 redSeed greenSeed)
    · obtain ⟨initial⟩:=CoupledFirstWindow291.build lower upper F frame first factory cycleFree
      have sameOther : initial.other=data.other := by
        rcases data.choice with ⟨dc,ho⟩|⟨dc,ho⟩ <;>
          rcases initial.choice with ⟨ic,io⟩|⟨ic,io⟩
        · exact io.trans ho.symm
        · exact False.elim (F.rg (dc.symm.trans ic))
        · exact False.elim (F.rg (ic.symm.trans dc))
        · exact io.trans ho.symm
      have physicalBase : Family colour data.other factory.spine.W frame.clean
          (fun side=>CoupledReturnProfiles291.initial m p (numberSide first side)) 1 := by
        simpa only [sameOther] using initial.family
      have each : ∀ side,∃ labels : Fin (CoupledReturnProfiles291.initial m p side) → Fin (8*m+1),
          Function.Injective labels ∧ (∀ i,labels i∈supports side) ∧
          ∀ i,(missing colour data.other factory.spine.W (labels i)).length≤1 := by
        intro side
        have raw : ∃ labels : Fin (CoupledReturnProfiles291.initial m p (numberSide first (realSide first side))) → Fin (8*m+1),
            Function.Injective labels ∧ (∀ i,labels i∈supports side) ∧
            ∀ i,(missing colour data.other factory.spine.W (labels i)).length≤1 :=
          ⟨physicalBase.labels (realSide first side),physicalBase.injective (realSide first side),
            physicalBase.inside (realSide first side),physicalBase.defects (realSide first side)⟩
        rw [number_real first side] at raw
        exact raw
      let base : Family colour data.other factory.spine.W supports (CoupledReturnProfiles291.initial m p) 1 := {
        labels:=fun side=>Classical.choose (each side)
        injective:=fun side=>(Classical.choose_spec (each side)).1
        inside:=fun side=>(Classical.choose_spec (each side)).2.1
        defects:=fun side=>(Classical.choose_spec (each side)).2.2 }
      exact cycleFree (CoupledAbsentReturn291.other_cycle_from_no_wanted_seed C different eight data.rounds base
        (fun side=>(guards.2.1 side).2.2.2.2.2.2) guards.2.2.2
        (fun xs nd inside clique=>cliqueCap false xs data.other (Or.inr rfl) nd inside clique)
        (fun seed=>greenSeed ⟨false,seed⟩))
  · exact cycleFree (CoupledAbsentReturn291.wanted_cycle_from_no_other_seed C different eight data.rounds guards.2.2.2
      (fun xs nd inside clique=>cliqueCap false xs factory.spine.chosen (Or.inl rfl) nd inside clique)
      (fun seed=>redSeed ⟨false,seed⟩))

theorem annexA_extension (n : Nat) (lower : 583≤n) (upper : n≤1401) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m:=n/2
  have same : n=2*m+1:=by dsimp only [m];omega
  have lowerM : 291≤m:=by dsimp only [m];omega
  have upperM : m≤700:=by dsimp only [m];omega
  have order : 4*n-3=8*m+1:=by omega
  have conclusion : AnnexA (2*m+1) (8*m+1):=
    (annexA_iff_ramseyProperty (by omega : 2≤2*m+1)).mpr (ramsey_m lowerM upperM)
  simpa only [←same,←order] using conclusion

theorem annexA_all_odd_from583 (n : Nat) (lower : 583≤n) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  by_cases later : 1403≤n
  · exact LowerCoupledOddBand701.annexA_all_odd_from1403 n later odd
  · exact annexA_extension n lower (by omega) odd

/-- Explicit semantic comparison with the colouring Ramsey upper bound.
No equality of Ramsey numbers and no even/smaller-odd coverage is claimed. -/
theorem ramseyProperty_all_odd_from583 (n : Nat) (lower : 583≤n) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_all_odd_from583 n lower odd)

#print axioms ramsey_m
#print axioms annexA_extension
#print axioms annexA_all_odd_from583
#print axioms ramseyProperty_all_odd_from583
end Erdos556External.CoupledOddBand291
