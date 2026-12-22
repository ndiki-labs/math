module
public meta import Lean.PrivateName
import all Erdos556External.EvenTripleCut116
import all Erdos556External.ActualSeparatorBudget
import Lean

/-! Christian Hissibini. Gluing the actual two sides across at most one
vertex in the relaxed minimal core, with base order 4k−3. -/
namespace Erdos556External.EvenCutAtMostOne116

open Erdos556 RamseyC9 EvenRelaxedCore116 ExteriorPotential
set_option autoImplicit false

macro "separatorCapFact%" owner:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore owner.getId name.getId))

private theorem glue_cap (c x y : Nat) (xSmall : x≤2*c) (ySmall : y≤2*c) :
    WoodallEven.cap c x+WoodallEven.cap c y≤WoodallEven.cap c (x+y) := by
  by_cases low : x+y≤2*c+1
  · exact (separatorCapFact% Erdos556External.WoodallEven Erdos556External.WoodallEven.cap_add)
      c x y low
  have big : ¬x+y≤2*c := by omega
  have notSmall : ¬x+y≤c := by omega
  have mixed (a b : Nat) (aSmall : a≤c) (bLarge : c<b) (bTop : b≤2*c)
      (total : 2*c<a+b) :
      WoodallEven.cap c a+WoodallEven.cap c b≤WoodallEven.cap c (a+b) := by
    have pair := (separatorCapFact% Erdos556External.ExteriorPotential Erdos556External.ExteriorPotential.bounded_pair)
      aSmall (show b-c≤c by omega) (show c≤a+(b-c) by omega)
    rw [show a+(b-c)-c=a+b-2*c by omega] at pair
    simp only [WoodallEven.cap,if_pos aSmall,if_neg (show ¬b≤c by omega),if_pos bTop,
      if_neg (show ¬a+b≤c by omega),if_neg (show ¬a+b≤2*c by omega)]
    omega
  by_cases left : x≤c
  · exact mixed x y left (by omega) ySmall (by omega)
  by_cases right : y≤c
  · simpa only [Nat.add_comm] using mixed y x right (by omega) xSmall (by omega)
  have add := (separatorCapFact% Erdos556External.ExteriorPotential Erdos556External.ExteriorPotential.triangle_add)
    (x-c) (y-c)
  rw [show x-c+(y-c)=x+y-2*c by omega] at add
  simp only [WoodallEven.cap,if_neg left,if_neg right,if_pos xSmall,if_pos ySmall,
    if_neg notSmall,if_neg big]
  omega

private theorem origin_balance {k : Nat} (large : 116≤k) :
    ceiling k (base k)+3*k=k*base k+2 := by
  let u := k-1
  have origin : ceiling k (base k) = 2*triangle (2*k-2) := by
    rw [ceiling,if_pos (Nat.le_refl _),
      show base k-1=2*(2*k-2) by unfold base;omega]
    have top : ¬2*(2*k-2)≤2*k-2 := by omega
    rw [WoodallEven.cap,if_neg top,if_pos (Nat.le_refl _)]
    simp [triangle,two_mul]
  rw [origin,(separatorCapFact% Erdos556External.ExteriorPotential Erdos556External.ExteriorPotential.triangle_double),
    show 2*k-2=2*u by dsimp only [u];omega,
    show base k=4*u+1 by dsimp only [base,u];omega,
    show k=u+1 by dsimp only [u];omega]
  ring

private theorem ramp_growth {k t s : Nat} (large : 116≤k) (above : base k≤t) (fits : t≤s) :
    ceiling k t+(k+18)*(s-t)≤ceiling k s :=
  (separatorCapFact% Erdos556External.EvenTripleCut116 Erdos556External.EvenTripleCut116.growth)
    large above fits

/-- A true anticomplete split cannot have only zero or one removed vertex. -/
theorem no_partition {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x}
    {blue : Fin 3} (absence : ¬MonochromaticCycle (2*k) colour)
    (H : Core k colour symmetric blue) (A S B : List (Fin (8*k-3)))
    (cover : (A++S++B).Perm H.vertices) (first : A≠[]) (second : B≠[])
    (small : S.length≤1) (sorted : A.length≤B.length)
    (noCross : ∀ x∈A,∀ y∈B,¬(colourGraph colour symmetric blue).Adj x y) : False := by
  let G := colourGraph colour symmetric blue
  let s := H.vertices.length
  let j := S.length
  let X := A++S
  let Y := S++B
  let a := X.length
  let w := Y.length
  have sum := cover.length_eq
  simp only [List.length_append] at sum
  have Apos : 0<A.length := List.length_pos_iff.2 first
  have Bpos : 0<B.length := List.length_pos_iff.2 second
  have aForm : a=A.length+j := by simp [a,X,j]
  have wForm : w=j+B.length := by simp [w,Y,j]
  have mass : a+w=s+j := by dsimp only [s,j] at *;omega
  have aSmall : a<s := by dsimp only [s,j] at *;omega
  have wSmall : w<s := by dsimp only [s,j] at *;omega
  have aPos : 1≤a := by omega
  have wPos : 1≤w := by omega
  have aOrder : a≤w := by omega
  have top : s≤8*k-3 := H.upper
  have baseLo : base k≤s := by dsimp only [base,s];have h := H.lower;omega
  have baseLt : base k<s := by dsimp only [base,s];have h := H.lower;omega
  have jSmall : j≤1 := small
  have aRoom : a≤4*k := by omega
  have nodup := cover.nodup_iff.mpr H.distinct
  have ndX : X.Nodup := (List.nodup_append.mp nodup).1
  have indexed : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using nodup
  have ndY : Y.Nodup := (List.nodup_append.mp indexed).2.1
  have budget := ActualSeparatorBudget.host_edge_budget G H.vertices A S B cover noCross
  change G.edgeCountIn H.vertices≤G.edgeCountIn X+G.edgeCountIn Y at budget
  have capX := H.proper X ndX aSmall
  have capY := H.proper Y ndY wSmall
  change G.edgeCountIn X≤ceiling k a at capX
  change G.edgeCountIn Y≤ceiling k w at capY
  have strict := H.above
  change ceiling k s<G.edgeCountIn H.vertices at strict
  have linX : G.edgeCountIn X≤k*a :=
    EvenTailCore1502.linear_list_cap (by omega) colour symmetric blue absence X ndX aRoom
  have side : k+20≤a := by
    obtain ⟨x,member⟩ := List.exists_mem_of_ne_nil A first
    have live : x∈H.vertices := cover.subset (List.mem_append_left B (List.mem_append_left S member))
    have minimum := H.minimum x live
    have count := ActualSeparatorBudget.side_order_of_actual_degree G H.vertices A S B
      cover noCross x member minimum
    have offsetLower : 19≤offset k := by unfold offset;omega
    have n := H.lower
    dsimp only [s,j] at *
    omega
  have timesJ : k*j≤k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k jSmall
  by_cases Ylarge : base k≤w
  · have exchange : k*a=k*(s-w)+k*j := by
      rw [←Nat.mul_add]
      congr 1
      omega
    have gain : k*j≤18*(s-w) := by omega
    have rise := ramp_growth large Ylarge wSmall.le
    rw [Nat.add_mul] at rise
    omega
  have wRoom : w≤4*k := by unfold base at Ylarge;omega
  have linY : G.edgeCountIn Y≤k*w :=
    EvenTailCore1502.linear_list_cap (by omega) colour symmetric blue absence Y ndY wRoom
  let d := s-base k
  have positive : 1≤d := by dsimp only [d];omega
  have total : base k+d=s := Nat.add_sub_of_le baseLo
  have rise : ceiling k (base k)+(k+18)*d≤ceiling k s :=
    ramp_growth large (Nat.le_refl _) baseLo
  by_cases far : k≤4*d
  · have edgeLinear : k*a+k*w=k*s+k*j := by rw [←Nat.mul_add,mass,Nat.mul_add]
    have scalar := origin_balance large
    have pay : k*s=k*base k+k*d := by rw [←Nat.mul_add,total]
    rw [Nat.add_mul] at rise
    omega
  let c := 2*k-2
  have leftRoom : a-1≤2*c := by unfold c base at *;omega
  have rightRoom : w-1≤2*c := by unfold c base at *;omega
  have subSum : a-1+(w-1)≤s-1 := by omega
  have allCaps := glue_cap c (a-1) (w-1) leftRoom rightRoom
  have growCap :=
    (separatorCapFact% Erdos556External.WoodallEven Erdos556External.WoodallEven.cap_mono)
    c _ _ subSum
  have belowX : a≤base k := by omega
  have belowY : w≤base k := by omega
  rw [ceiling,if_pos belowX] at capX
  rw [ceiling,if_pos belowY] at capY
  have old : ceiling k (base k) = 2*triangle c := by
    rw [ceiling,if_pos (Nat.le_refl _),show base k-1=2*c by unfold c base;omega]
    change WoodallEven.cap c (2*c)=2*triangle c
    have topC : ¬2*c≤c := by unfold c;omega
    rw [WoodallEven.cap,if_neg topC,if_pos (Nat.le_refl _)]
    simp [triangle,two_mul]
  have beyond : ¬s-1≤2*c := by unfold c base at *;omega
  have oldAtS : WoodallEven.cap c (s-1)=2*triangle c+triangle d := by
    have deeper : ¬s-1≤c := by omega
    have distance : s-1-2*c=d := by unfold c d base;omega
    rw [WoodallEven.cap,if_neg deeper,if_neg beyond,distance]
  have delta : triangle d≤(k+18)*d := by
    have fact :=
      (separatorCapFact% Erdos556External.ExteriorPotential Erdos556External.ExteriorPotential.triangle_double) d
    have product := Nat.mul_le_mul_left d (show d+1≤2*(k+18) by omega)
    rw [show d*(2*(k+18))=2*((k+18)*d) by ring] at product
    omega
  change G.edgeCountIn X≤WoodallEven.cap c (a-1) at capX
  change G.edgeCountIn Y≤WoodallEven.cap c (w-1) at capY
  rw [oldAtS] at growCap
  omega

/-- The actual induced core remains connected after deleting at most one vertex. -/
theorem connected_after_small_removal {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x}
    {blue : Fin 3} (absence : ¬MonochromaticCycle (2*k) colour)
    (H : Core k colour symmetric blue)
    (D : Set {v : Fin (8*k-3) // v∈H.vertices}) (few : D.ncard≤1) :
    ((coreGraph H).induce Dᶜ).Connected := by
  let G := colourGraph colour symmetric blue
  refine InitialCoreConnectivity.connectedAfterDeletion_onFamily (k := 2)
    (InitialCoreConnectivity.actualGraph G) H.vertices H.distinct (by have h := H.lower;omega) ?_ D (by omega)
  · intro S A B small cover left right noCross
    by_cases ordered : A.length≤B.length
    · exact no_partition large absence H A S B cover left right (by omega) ordered noCross
    have rotate : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have swap : (B++S).Perm (S++B) := List.perm_append_comm
    have exchanged : (B++S++A).Perm (A++S++B) := by
      simpa only [List.append_assoc] using rotate.trans (swap.append_left A)
    exact no_partition large absence H B S A (exchanged.trans cover) right left (by omega)
      (by omega) (fun x hx y hy e => noCross y hy x hx (G.symmetric e))

#check no_partition
#print axioms no_partition
#check connected_after_small_removal
#print axioms connected_after_small_removal

end Erdos556External.EvenCutAtMostOne116
