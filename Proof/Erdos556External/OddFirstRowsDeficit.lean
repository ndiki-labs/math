module
import all Erdos556External.OddAdaptiveCutLists
import all Erdos556External.ActualFamilyEdgeCount
import Mathlib.Tactic.Linarith

/-! Christian Hissibini, private. The deficit of the smaller
component when the host is at the first or second ramp order. The formula
comes from the actual edges of the larger union and the actual
crossing incidences to the separator. -/
namespace Erdos556External.OddFirstRowsDeficit

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator
open scoped Classical
set_option autoImplicit false

private theorem twice_choose (n : Nat) (positive : 1≤n) :
    2*(Nat.choose n 2 : Int)=(n : Int)*((n : Int)-1) := by
  have count := InitialHereditaryCore.choose_twice n
  have lift : ((2*Nat.choose n 2 : Nat) : Int)=((n*(n-1) : Nat) : Int) := by exact_mod_cast count
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub positive,Nat.cast_one] using lift

theorem missing_bound {m α C g : Nat} (large : 87≤m) (room : 2*C+1≤m) (small : α≤27)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m C colour sym c} (cut : FirstSeparator K)
    [Fintype cut.A]
    (row : g=1 ∨ g=2) (size : K.vertices.length=4*m+g) (left : Nat.card cut.A=2*m-α) :
    let j : Int := (cut.removed.ncard : Int)-(α : Int)
    (cut.A.toSimpleGraphᶜ.edgeFinset.card : Int)≤
      (2*j-(g : Int)-2)*(m : Int)-(j-(g : Int)-1)*(α : Int)+
        (if g=1 then 0 else 2)-(g : Int)*(C+1 : Nat) := by
  classical
  dsimp only
  let G := colourGraph colour sym c
  let H := cut.A.toSimpleGraph
  let t := cut.removed.ncard
  have tBound : t≤29 := cut.few
  have mass := cut.mass
  obtain ⟨P⟩ := OddAdaptiveCutLists.from_cut cut
  let L := P.left
  let R := P.removed++P.right
  have lSize : L.length=2*m-α := P.left_size.trans left
  have rSize : R.length=2*m+g+α := by
    simp only [R,List.length_append,P.removed_size,P.right_size,t]
    omega
  have outer := P.cover.nodup_iff.mpr K.distinct
  have full : (P.left++(P.removed++P.right)).Nodup := by simpa only [List.append_assoc] using outer
  have lOnce : L.Nodup := (List.nodup_append.mp full).1
  have rOnce : R.Nodup := (List.nodup_append.mp full).2.1
  have enumeration : (L++R).Perm K.vertices := by simpa only [L,R,List.append_assoc] using P.cover
  have cross (x : Fin (8*m+1)) (hx : x∈L) : G.degreeIn R x≤P.removed.length := by
    dsimp only [R]
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G P.right x (P.noCross x hx),Nat.add_zero]
    exact List.countP_le_length
  have rows := CutEdgeBudget.row_sum_le L (G.degreeIn R) P.removed.length cross
  rw [lSize,P.removed_size] at rows
  have partition := G.edgeCountIn_append L R
  rw [G.edgeCountIn_perm enumeration] at partition
  have capR := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m) R rOnce
    (by omega) (by omega) colour sym c absence
  change G.edgeCountIn R≤Nat.choose (2*m) 2+Nat.choose (R.length-2*m+1) 2 at capR
  rw [show R.length-2*m+1=α+g+1 by omega] at capR
  have big := K.above
  have origin : ceiling m C K.vertices.length=4*m*m+m*g+(C+1)*g := by
    rcases row with rfl | rfl
    · rw [size,ceiling_step m C (4*m) (Nat.le_refl _),base_value m C room,
        show (4*m+4)/4=m+1 by omega,Nat.mul_one,Nat.mul_one]
      omega
    rw [size,show 4*m+2=(4*m+1)+1 by omega,
      ceiling_step m C (4*m+1) (by omega),ceiling_step m C (4*m) (Nat.le_refl _),
      base_value m C room,show (4*m+1+4)/4=m+1 by omega,show (4*m+4)/4=m+1 by omega]
    omega
  change ceiling m C K.vertices.length<G.edgeCountIn K.vertices at big
  rw [origin] at big
  let equivalent : cut.A ≃ {x : Fin (8*m+1) // x∈L} := Equiv.ofBijective
    (fun x=>⟨x.val.val.val,(P.left_member _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ same=>Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : {x : Fin (8*m+1) // x∈L} => z.val) same))),
      fun x=>by
        obtain ⟨u,same⟩ := (P.left_member _).mp x.property
        exact ⟨u,Subtype.ext same⟩⟩
  let J := (InitialCoreConnectivity.actualGraph G).induce {x | x∈L}
  let iso : H ≃g J := ⟨equivalent,by intro x y;rfl⟩
  have edges := Fintype.card_congr iso.mapEdgeSet
  rw [SimpleGraph.card_edgeSet,SimpleGraph.card_edgeSet] at edges
  have lCount : H.edgeFinset.card=G.edgeCountIn L :=
    edges.trans (ActualFamilyEdgeCount.eq_edgeCountIn G L lOnce)
  have split := Finset.card_union_add_card_inter H.edgeFinset Hᶜ.edgeFinset

  rw [←SimpleGraph.edgeFinset_sup,←SimpleGraph.edgeFinset_inf] at split
  simp only [←Set.ncard_coe_finset,coe_edgeFinset,sup_compl_eq_top,inf_compl_eq_bot] at split
  have cap : (⊤ : SimpleGraph cut.A).edgeSet.ncard=Nat.choose (Fintype.card cut.A) 2 := by
    rw [←coe_edgeFinset,Set.ncard_coe_finset,SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have zero : (⊥ : SimpleGraph cut.A).edgeSet.ncard=0 := by simp
  rw [cap,zero,Nat.add_zero] at split
  have countParts : Nat.choose (Fintype.card cut.A) 2=H.edgeFinset.card+Hᶜ.edgeFinset.card := by
    simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using split
  have order : Fintype.card cut.A=2*m-α := (Nat.card_eq_fintype_card (α := cut.A)).symm.trans left
  rw [order,lCount] at countParts
  have once := twice_choose (2*m-α) (by omega)
  have main := twice_choose (2*m) (by omega)
  have remainder := twice_choose (α+g+1) (by omega)
  have realLeft : ((2*m-α : Nat) : Int)=2*(m : Int)-(α : Int) := by omega
  rw [realLeft] at once
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at main remainder
  have crossing : ((L.map (G.degreeIn R)).sum : Int)≤(2*(m : Int)-(α : Int))*(t : Int) := by
    have bounded : ((L.map (G.degreeIn R)).sum : Int)≤
        ((2*m-α : Nat) : Int)*(t : Int) := by exact_mod_cast rows
    simpa only [realLeft] using bounded
  have addition : (G.edgeCountIn K.vertices : Int)=(G.edgeCountIn L : Int)+
      (G.edgeCountIn R : Int)+((L.map (G.degreeIn R)).sum : Int) := by exact_mod_cast partition
  have deficit : (Nat.choose (2*m-α) 2 : Int)=(G.edgeCountIn L : Int)+(Hᶜ.edgeFinset.card : Int) := by
    exact_mod_cast countParts
  have capacity : (G.edgeCountIn R : Int)≤(Nat.choose (2*m) 2 : Int)+(Nat.choose (α+g+1) 2 : Int) := by
    exact_mod_cast capR
  have surplus : 4*(m : Int)*(m : Int)+(m : Int)*(g : Int)+(C+1 : Nat)*(g : Int)<
      (G.edgeCountIn K.vertices : Int) := by exact_mod_cast big
  change (Hᶜ.edgeFinset.card : Int)≤
    (2*((t : Int)-(α : Int))-(g : Int)-2)*(m : Int)-
      ((t : Int)-(α : Int)-(g : Int)-1)*(α : Int)+(if g=1 then 0 else 2)-(g : Int)*(C+1 : Nat)
  rcases row with rfl | rfl
  · norm_num at remainder surplus capacity ⊢
    nlinarith only [once,main,remainder,crossing,addition,deficit,capacity,surplus]
  norm_num at remainder surplus capacity ⊢
  nlinarith only [once,main,remainder,crossing,addition,deficit,capacity,surplus]

#print axioms missing_bound

end Erdos556External.OddFirstRowsDeficit
