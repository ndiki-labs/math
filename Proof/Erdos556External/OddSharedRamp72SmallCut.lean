module
import all Erdos556External.AdaptiveRampQuadratic
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.VariableInitialPaths

/-! Christian Hissibini, private. The adaptive minimum core is connected
after deleting zero or one vertex. The near-base case uses the actual
Füredi–Gunderson cap on each glued side. -/
namespace Erdos556External.OddSharedRamp72SmallCut

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore VariableInitialPaths
set_option autoImplicit false

private theorem near_budget (m d j a b ea eb : ℚ)
    (large : 72≤m) (positive : 0<d) (near : 10*d<m) (few : 0≤j ∧ j≤1)
    (mass : a+b=4*m+d+j) (ordered : a≤b) (minSide : m≤a)
    (fa : a≤2*m → 2*ea≤a*(a-1))
    (fa' : 2*m≤a → 2*ea≤2*m*(2*m-1)+(a-2*m)*(a-2*m+1))
    (fb' : 2*m≤b → 2*eb≤2*m*(2*m-1)+(b-2*m)*(b-2*m+1)) :
    ea+eb≤m*(4*m+d)+10*d := by
  have bLarge : 2*m≤b := by linarith
  have eB := fb' bLarge
  let L := d+j
  have nonnegative : 0≤L := by dsimp only [L];linarith [few.1]
  have compact : 2*(ea+eb)≤8*m^2-4*m+L*(L+1) := by
    by_cases aLarge : 2*m≤a
    · have eA := fa' aLarge
      have product := mul_nonneg (sub_nonneg.mpr aLarge) (sub_nonneg.mpr bLarge)
      have same : L=a+b-4*m := by dsimp only [L];linarith
      rw [same]
      nlinarith only [eA,eB,product]
    have eA := fa (le_of_not_ge aLarge)
    let x := 2*m-a
    have xNonnegative : 0≤x := by dsimp only [x];linarith
    have top : x+L+1≤2*m := by dsimp only [x,L];linarith [few.2]
    have factor := mul_nonneg xNonnegative (sub_nonneg.mpr top)
    have first : a=2*m-x := by dsimp only [x];ring
    have last : b=2*m+L+x := by dsimp only [L,x];linarith
    rw [first] at eA
    rw [last] at eB
    nlinarith only [eA,eB,factor]
  have upper : L≤d+1 := by dsimp only [L];linarith [few.2]
  have monotone : L*(L+1)≤(d+1)*(d+2) :=
    mul_le_mul upper (by linarith) (by linarith) (by linarith)
  have square := mul_nonneg positive.le (show 0≤m-d by linarith)
  have product := mul_nonneg positive.le (show 0≤m by linarith)
  nlinarith only [compact,monotone,square,product,large,positive]

private theorem plain_cap {N : Nat} (G : Graph N) (xs : List (Fin N)) (nonempty : 1≤xs.length) :
    2*(G.edgeCountIn xs : ℚ)≤(xs.length : ℚ)*((xs.length : ℚ)-1) := by
  have natural := InitialHereditaryCore.complete_bound G xs
  have count : (G.edgeCountIn xs : ℚ)≤Nat.choose xs.length 2 := by exact_mod_cast natural
  have pairs := OddFixedCutCaps188.choose_two nonempty
  linarith only [count,pairs]

private theorem odd_cap {N m : Nat} (large : 72≤m) (colour : Erdos556.EdgeColouring N)
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (xs : List (Fin N)) (nd : xs.Nodup)
    (lower : 2*m≤xs.length) (upper : xs.length≤4*m) :
    2*((colourGraph colour sym c).edgeCountIn xs : ℚ)≤
      2*(m : ℚ)*(2*(m : ℚ)-1)+((xs.length : ℚ)-2*m)*((xs.length : ℚ)-2*m+1) := by
  have natural := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m)
    xs nd lower upper colour sym c absence
  have count : ((colourGraph colour sym c).edgeCountIn xs : ℚ)≤
      (Nat.choose (2*m) 2 : ℚ)+(Nat.choose (xs.length-2*m+1) 2 : ℚ) := by exact_mod_cast natural
  have first := OddFixedCutCaps188.choose_two (n := 2*m) (by omega)
  have last := OddFixedCutCaps188.choose_two (n := xs.length-2*m+1) (by omega)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at first
  simp only [Nat.cast_add,Nat.cast_sub lower,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at last
  nlinarith only [first,last,count]

private theorem no_ordered {m C : Nat} (large : 72≤m) (offset : 10≤C) (room : 2*C+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (H : Core m C colour sym c)
    (A S B : List (Fin (8*m+1))) (cover : (A++S++B).Perm H.vertices)
    (left : A≠[]) (right : B≠[]) (few : S.length≤1) (ordered : A.length≤B.length)
    (noCross : ∀ x∈A,∀ y∈B,¬(colourGraph colour sym c).Adj x y) : False := by
  let G := colourGraph colour sym c
  let U := A++S
  let W := S++B
  let s := H.vertices.length
  let j := S.length
  let a := U.length
  let b := W.length
  have hSize := cover.length_eq
  simp only [List.length_append] at hSize
  have total : a+b=s+j := by dsimp only [a,b,U,W,s,j];simp only [List.length_append];omega
  have aPos : 0<A.length := List.length_pos_iff.mpr left
  have bPos : 0<B.length := List.length_pos_iff.mpr right
  have order : a≤b := by dsimp only [a,b,U,W];simp only [List.length_append];omega
  have aShort : a<s := by dsimp only [s,j,a,U];simp only [List.length_append];omega
  have bShort : b<s := by dsimp only [s,j,b,W];simp only [List.length_append];omega
  have low : 4*m+1≤s := H.lower
  have high : s≤8*m+1 := H.upper
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A left
  have xmin := H.minimum x (cover.subset (List.mem_append_left B (List.mem_append_left S hx)))
  have minSide : m+(C+2)≤a := by
    have got := ActualSeparatorBudget.side_order_of_actual_degree G H.vertices A S B cover noCross x hx xmin
    change (s+3)/4+(C+1)+1≤A.length+S.length at got
    dsimp only [a,U];simp only [List.length_append]
    omega
  have totalNd := cover.nodup_iff.mpr H.distinct
  have uNd : U.Nodup := (List.nodup_append.mp totalNd).1
  have reassoc : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using totalNd
  have wNd : W.Nodup := (List.nodup_append.mp reassoc).2.1
  have actual := ActualSeparatorBudget.host_edge_budget G H.vertices A S B cover noCross
  change G.edgeCountIn H.vertices≤G.edgeCountIn U+G.edgeCountIn W at actual
  have above := H.above
  change ceiling m C s<G.edgeCountIn H.vertices at above
  by_cases big : 4*m≤b
  · have march := VariableSmallCutBudget.ceiling_growth m C b s big bShort.le
    have bounded := H.proper W wNd bShort
    change G.edgeCountIn W≤ceiling m C b at bounded
    have boundedU := H.proper U uNd aShort
    change G.edgeCountIn U≤ceiling m C a at boundedU
    have nearU := VariableSmallCutBudget.ceiling_near_base m C a room (by omega)
    have cost : m*j≤m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m few
    have extra : m+4*C+8≤C*(s-b) := by
      have scaled := Nat.mul_le_mul_right (s-b) offset
      omega
    have identity : m*a=m*(s-b)+m*j := by rw [←Nat.mul_add];congr 1;omega
    rw [Nat.add_mul] at march
    omega
  have smallSize : a≤4*m := by omega
  have uLinear := (fixedSmallCoreFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
    (by omega : 2≤m) colour sym c absence U uNd smallSize
  let d := s-4*m
  have dPos : 0<d := by dsimp only [d];omega
  have shape : s=4*m+d := by dsimp only [d];omega
  have rawRise := AdaptiveRampQuadratic.ramp_lower room (by omega : 4*m≤s)
  have old : ((ceiling m C s : Nat) : ℚ)<
      (G.edgeCountIn U : ℚ)+(G.edgeCountIn W : ℚ) := by exact_mod_cast (above.trans_le actual)
  have shift : (s : ℚ)-4*(m : ℚ)=(d : ℚ) := by
    have n : (s : ℚ)=4*(m : ℚ)+(d : ℚ) := by exact_mod_cast shape
    linarith
  rw [shift] at rawRise
  have rate : (10 : ℚ)≤(C : ℚ) := by exact_mod_cast offset
  have scaled := mul_le_mul_of_nonneg_right rate (show 0≤(d : ℚ) by positivity)
  have rise : (m : ℚ)*(s : ℚ)+10*(d : ℚ)+(d : ℚ)^2/8≤(ceiling m C s : ℚ) := by
    linarith only [rawRise,scaled]
  by_cases far : m≤10*d
  · have wLinear := (fixedSmallCoreFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
      (by omega : 2≤m) colour sym c absence W wNd (by omega)
    have uQ : (G.edgeCountIn U : ℚ)≤(m : ℚ)*(a : ℚ) := by exact_mod_cast uLinear
    have wQ : (G.edgeCountIn W : ℚ)≤(m : ℚ)*(b : ℚ) := by exact_mod_cast wLinear
    have farQ : (m : ℚ)≤10*(d : ℚ) := by exact_mod_cast far
    have costN : m*j≤m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m few
    have costQ : (m : ℚ)*(j : ℚ)≤(m : ℚ) := by exact_mod_cast costN
    have massQ : (a : ℚ)+(b : ℚ)=(s : ℚ)+(j : ℚ) := by exact_mod_cast total
    have eq : (m : ℚ)*((a : ℚ)+(b : ℚ))=(m : ℚ)*((s : ℚ)+(j : ℚ)) :=
      congrArg (fun x : ℚ => (m : ℚ)*x) massQ
    nlinarith only [old,rise,uQ,wQ,farQ,costQ,eq,sq_nonneg (d : ℚ)]
  have massQ : (a : ℚ)+(b : ℚ)=4*(m : ℚ)+(d : ℚ)+(j : ℚ) := by
    exact_mod_cast (show a+b=4*m+d+j by omega)
  have bound := near_budget m d j a b (G.edgeCountIn U) (G.edgeCountIn W)
    (by exact_mod_cast large) (by exact_mod_cast dPos)
    (by exact_mod_cast (show 10*d<m by omega))
    ⟨by positivity,by exact_mod_cast few⟩ massQ (by exact_mod_cast order)
    (by exact_mod_cast (show m≤a by omega))
    (fun _ => plain_cap G U (by omega))
    (fun h => odd_cap large colour sym c absence U uNd (by exact_mod_cast h) smallSize)
    (fun h => odd_cap large colour sym c absence W wNd (by exact_mod_cast h) (by omega))
  rw [show (4 : ℚ)*(m : ℚ)+(d : ℚ)=(s : ℚ) by exact_mod_cast shape.symm] at bound
  nlinarith only [old,rise,bound,sq_nonneg (d : ℚ)]

theorem connected_after_one {m C : Nat} (large : 72≤m) (offset : 10≤C) (room : 2*C+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (H : Core m C colour sym c)
    (D : Set {v : Fin (8*m+1) // v∈H.vertices}) (few : D.ncard≤1) :
    ((coreGraph H).induce Dᶜ).Connected := by
  let G := colourGraph colour sym c
  refine InitialCoreConnectivity.connectedAfterDeletion_onFamily (k := 2)
    (InitialCoreConnectivity.actualGraph G) H.vertices H.distinct (by have h := H.lower;omega) ?_ D (by omega)
  · intro S A B small cover left right noCross
    by_cases order : A.length≤B.length
    · exact no_ordered large offset room absence H A S B cover left right (by omega) order noCross
    have rotate : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have swap : (B++S).Perm (S++B) := List.perm_append_comm
    have exchanged : (B++S++A).Perm (A++S++B) := by
      simpa only [List.append_assoc] using rotate.trans (swap.append_left A)
    exact no_ordered large offset room absence H B S A (exchanged.trans cover) right left (by omega)
      (by omega) (fun x hx y hy e => noCross y hy x hx (G.symmetric e))

#print axioms connected_after_one

end Erdos556External.OddSharedRamp72SmallCut
