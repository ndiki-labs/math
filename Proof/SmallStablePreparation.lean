module
import all SmallStableReserves

namespace Erdos556External.SmallStablePreparation
open Erdos556 CommonNeighbourPools
set_option autoImplicit false

structure Prepared {N m : Nat} (colour : EdgeColouring N) (red green blue : Fin 3)
    (A B : List (Fin N)) where
  reserves : SmallStableReserves.Pair (m:=m) colour blue A B
  X : List (Fin N)
  Y : List (Fin N)
  partitionND : (X++Y).Nodup
  xInside : X⊆reserves.remaining
  yInside : Y⊆reserves.remaining
  covers : ∀ v,v∈reserves.remaining ↔ v∈X++Y
  order : X.length+Y.length=4*m+1
  large : 2*m+1≤X.length ∨ 2*m+1≤Y.length
  noGreenX : ∀ x∈X,∀ a∈A,colour x a≠green
  noGreenY : ∀ y∈Y,∀ b∈B,colour y b≠green
  limitedX : SmallStablePools.Limited colour red reserves.left X
  limitedY : SmallStablePools.Limited colour red reserves.right Y
  commonX : ∀ u∈X,∀ v∈X,m-1≤(common reserves.left colour red u v).length
  commonY : ∀ u∈Y,∀ v∈Y,m-1≤(common reserves.right colour red u v).length
  weakRight : ∀ w∈X,(neighbours B colour green w).length≤1 →
    ∀ y∈Y,m-2≤(common reserves.right colour red w y).length
  weakLeft : ∀ w∈Y,(neighbours A colour green w).length≤1 →
    ∀ x∈X,m-2≤(common reserves.left colour red w x).length

theorem recruit {N m : Nat} (seven : 7≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aLower : 2*m-3≤A.length) (aUpper : A.length≤2*m)
    (bLower : 2*m-3≤B.length) (bUpper : B.length≤2*m)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cut : ∀ x∈A,∀ y∈B,colour x y=green)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    Nonempty (Prepared (m:=m) colour red green blue A B) := by
  classical
  obtain ⟨P⟩ := SmallStableReserves.recruit seven many colour symmetric blue A B aND bND apart
    aLower aUpper bLower bUpper aClique bClique cycleFree
  let X := P.remaining.filter (fun x => decide (∀ a∈A,colour x a≠green))
  let Y := DistinctRepresentatives.available P.remaining X
  have xData : ∀ x,x∈X ↔ x∈P.remaining ∧ ∀ a∈A,colour x a≠green := by
    intro x;simp [X]
  have yData : ∀ x,x∈Y ↔ x∈P.remaining ∧ x∉X := fun x =>
    DistinctRepresentatives.mem_available x P.remaining X
  have xInside : X⊆P.remaining := fun x hx => ((xData x).mp hx).1
  have yInside : Y⊆P.remaining := fun x hx => ((yData x).mp hx).1
  have xND : X.Nodup := P.remainingND.filter _
  have yND : Y.Nodup := P.remainingND.filter _
  have xyApart : ∀ x∈X,∀ y∈Y,x≠y := by
    intro x hx y hy eq
    exact ((yData y).mp hy).2 (eq ▸ hx)
  have joined : (X++Y).Nodup := List.nodup_append.mpr ⟨xND,yND,xyApart⟩
  have covers : ∀ x,x∈P.remaining ↔ x∈X++Y := by
    intro x
    constructor
    · intro hx
      by_cases inX : x∈X
      · exact List.mem_append_left _ inX
      · exact List.mem_append_right _ ((yData x).mpr ⟨hx,inX⟩)
    · intro hx
      rcases List.mem_append.mp hx with left|right
      · exact xInside left
      · exact yInside right
  have order : X.length+Y.length=4*m+1 := by
    have lower := P.remainingND.length_le_of_subset (fun x hx => (covers x).mp hx)
    have upper := joined.length_le_of_subset (fun x hx => (covers x).mpr hx)
    simp only [List.length_append,P.remainingOrder] at lower upper
    omega
  have noGreenX : ∀ x∈X,∀ a∈A,colour x a≠green := fun x hx => ((xData x).mp hx).2
  have noGreenY : ∀ y∈Y,∀ b∈B,colour y b≠green := by
    intro y hy
    have outside := P.remainingOutside y (yInside hy)
    rcases CliqueKernelPaths.no_green_side (by omega : 2≤m) colour symmetric green A B aND bND
      (by omega) (by omega) apart cut cycleFree y outside.1 outside.2 with noA|noB
    · exact False.elim (((yData y).mp hy).2 ((xData y).mpr ⟨yInside hy,noA⟩))
    · exact noB
  have limits (core stock family : List (Fin N)) (inside : stock⊆core)
      (familyInside : family⊆P.remaining)
      (blueCap : ∀ x∈P.remaining,(neighbours stock colour blue x).length≤1)
      (greenFree : ∀ x∈family,∀ a∈core,colour x a≠green) :
      SmallStablePools.Limited colour red stock family := by
    intro x hx a ha b hb xa xb
    have member (u) (hu : u∈stock) (notRed : colour x u≠red) : u∈neighbours stock colour blue x := by
      have palette := CliqueKernelClosure.colour_palette red green blue (colour x u) rg rb gb
      have edge := (palette.resolve_left notRed).resolve_left (greenFree x hx u (inside hu))
      simpa only [neighbours,List.mem_filter,decide_eq_true_eq] using And.intro hu edge
    apply Classical.byContradiction
    intro ne
    have nd : [a,b].Nodup := by simp [ne]
    have subset : [a,b]⊆neighbours stock colour blue x := by
      intro y hy
      simp at hy
      rcases hy with rfl|rfl
      · exact member _ ha xa
      exact member _ hb xb
    have le : 2≤(neighbours stock colour blue x).length:=nd.length_le_of_subset subset
    have := blueCap x (familyInside hx)
    omega
  have normalPools (core stock family : List (Fin N))
      (inside : stock⊆core) (size : m+1≤stock.length)
      (familyInside : family⊆P.remaining)
      (blueCap : ∀ x∈P.remaining,(neighbours stock colour blue x).length≤1)
      (greenFree : ∀ x∈family,∀ a∈core,colour x a≠green) :
      ∀ u∈family,∀ v∈family,m-1≤(common stock colour red u v).length := by
    intro u hu v hv
    have budget := CliqueForestRedPools.common_red_budget colour red green blue rg rb gb stock u v
      (blueCap u (familyInside hu)) (blueCap v (familyInside hv))
    have first := CliqueForestRedPools.no_green_count colour green stock u (fun a ha => greenFree u hu a (inside ha))
    have last := CliqueForestRedPools.no_green_count colour green stock v (fun a ha => greenFree v hv a (inside ha))
    omega
  have weakPools (core stock firstFamily lastFamily : List (Fin N))
      (stockND : stock.Nodup) (inside : stock⊆core) (size : m+1≤stock.length)
      (firstInside : firstFamily⊆P.remaining) (lastInside : lastFamily⊆P.remaining)
      (blueCap : ∀ x∈P.remaining,(neighbours stock colour blue x).length≤1)
      (greenFree : ∀ x∈lastFamily,∀ a∈core,colour x a≠green) :
      ∀ w∈firstFamily,(neighbours core colour green w).length≤1 →
        ∀ y∈lastFamily,m-2≤(common stock colour red w y).length := by
    intro w hw small y hy
    have sub : neighbours stock colour green w ⊆ neighbours core colour green w := by
      intro z hz
      have info : z∈stock ∧ colour w z=green := by simpa [neighbours] using hz
      simpa [neighbours] using And.intro (inside info.1) info.2
    have wGreen : (neighbours stock colour green w).length≤1 :=
      Nat.le_trans ((List.Nodup.length_le_of_subset (stockND.filter _)) sub) small
    have yGreen := CliqueForestRedPools.no_green_count colour green stock y (fun a ha => greenFree y hy a (inside ha))
    have budget := CliqueForestRedPools.common_red_budget colour red green blue rg rb gb stock w y
      (blueCap w (firstInside hw)) (blueCap y (lastInside hy))
    omega
  exact ⟨{
    reserves := P
    X := X
    Y := Y
    partitionND := joined
    xInside := xInside
    yInside := yInside
    covers := covers
    order := order
    large := by omega
    noGreenX := noGreenX
    noGreenY := noGreenY
    limitedX := limits A P.left X P.leftInside xInside P.leftBlue noGreenX
    limitedY := limits B P.right Y P.rightInside yInside P.rightBlue noGreenY
    commonX := normalPools A P.left X P.leftInside P.leftStock xInside P.leftBlue noGreenX
    commonY := normalPools B P.right Y P.rightInside P.rightStock yInside P.rightBlue noGreenY
    weakRight := weakPools B P.right X Y P.rightND P.rightInside P.rightStock xInside yInside P.rightBlue noGreenY
    weakLeft := weakPools A P.left Y X P.leftND P.leftInside P.leftStock yInside xInside P.leftBlue noGreenX }⟩

#print axioms Erdos556External.SmallStablePreparation.recruit
end Erdos556External.SmallStablePreparation

namespace Erdos556External.SmallStableReserves
open Erdos556
set_option autoImplicit false

def Pair.swap {N m : Nat} {colour : EdgeColouring N} {blue : Fin 3}
    {A B : List (Fin N)} (P : Pair (m:=m) colour blue A B) : Pair (m:=m) colour blue B A where
  eligible := P.eligible
  eligibleExact := by
    intro v
    rw [P.eligibleExact]
    constructor <;> intro h <;> exact ⟨h.2,h.1⟩
  jA := P.jB
  jB := P.jA
  forestA := P.forestB
  forestB := P.forestA
  left := P.right
  right := P.left
  leftND := P.rightND
  rightND := P.leftND
  leftInside := P.rightInside
  rightInside := P.leftInside
  leftOrder := P.rightOrder
  rightOrder := P.leftOrder
  leftStock := P.rightStock
  rightStock := P.leftStock
  representativesApart := fun x hx y hy => (P.representativesApart y hy x hx).symm
  coreWitnessBudget := by have bound := P.coreWitnessBudget;omega
  remaining := P.remaining
  remainingND := P.remainingND
  remainingOrder := P.remainingOrder
  remainingOutside := fun v hv => ⟨(P.remainingOutside v hv).2,(P.remainingOutside v hv).1⟩
  remainingFresh := fun v hv => ⟨(P.remainingFresh v hv).2,(P.remainingFresh v hv).1⟩
  leftBlue := P.rightBlue
  rightBlue := P.leftBlue
end Erdos556External.SmallStableReserves

namespace Erdos556External.SmallStablePreparation
open Erdos556
set_option autoImplicit false

def Prepared.swap {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {A B : List (Fin N)} (P : Prepared (m:=m) colour red green blue A B) :
    Prepared (m:=m) colour red green blue B A where
  reserves := P.reserves.swap
  X := P.Y
  Y := P.X
  partitionND := by
    have data := List.nodup_append.mp P.partitionND
    exact List.nodup_append.mpr ⟨data.2.1,data.1,fun y hy x hx => (data.2.2 x hx y hy).symm⟩
  xInside := P.yInside
  yInside := P.xInside
  covers := by
    intro v
    constructor
    · intro hv
      rcases List.mem_append.mp ((P.covers v).mp hv) with hx|hy
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ hy
    · intro hv
      apply (P.covers v).mpr
      rcases List.mem_append.mp hv with hy|hx
      · exact List.mem_append_right _ hy
      · exact List.mem_append_left _ hx
  order := by have size := P.order;omega
  large := P.large.elim (fun h => Or.inr h) (fun h => Or.inl h)
  noGreenX := P.noGreenY
  noGreenY := P.noGreenX
  limitedX := P.limitedY
  limitedY := P.limitedX
  commonX := P.commonY
  commonY := P.commonX
  weakRight := P.weakLeft
  weakLeft := P.weakRight

#print axioms Erdos556External.SmallStablePreparation.Prepared.swap
end Erdos556External.SmallStablePreparation

