module
import all Erdos556External.CliqueKernelReserves
import all Erdos556External.CliqueKernelPaths
import all Erdos556External.CliqueForestRedPools

/-! Private #556, Christian Hissibini.
Recruit the same exterior, both forests, the no-green partition and real
red common-neighbour pools for the large-order variant of C11-STABLES.
No intermediate objects or degree bounds are supplied. The final
two-clique contradiction and global stable-set bound remain OPEN.
-/
namespace Erdos556External.CliqueKernelPreparation
open Erdos556 CommonNeighbourPools
set_option autoImplicit false

structure Prepared {N m : Nat} (colour : EdgeColouring N) (red green blue : Fin 3)
    (A B : List (Fin N)) where
  reserves : CliqueKernelReserves.Pair (m:=m) colour blue A B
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
  commonX : ∀ u∈X,∀ v∈X,m≤(common reserves.left colour red u v).length
  commonY : ∀ u∈Y,∀ v∈Y,m≤(common reserves.right colour red u v).length
  weakRight : ∀ w∈X,(neighbours B colour green w).length≤1 →
    ∀ y∈Y,m-1≤(common reserves.right colour red w y).length
  weakLeft : ∀ w∈Y,(neighbours A colour green w).length≤1 →
    ∀ x∈X,m-1≤(common reserves.left colour red w x).length

theorem recruit {N m : Nat} (ten : 10≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aLower : 2*m-4≤A.length) (aUpper : A.length≤2*m)
    (bLower : 2*m-4≤B.length) (bUpper : B.length≤2*m)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cut : ∀ x∈A,∀ y∈B,colour x y=green)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    Nonempty (Prepared (m:=m) colour red green blue A B) := by
  classical
  obtain ⟨P⟩ := CliqueKernelReserves.recruit ten many colour symmetric blue A B aND bND apart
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
  have normalPools (core stock family : List (Fin N))
      (inside : stock⊆core) (size : 2*m-8≤stock.length)
      (familyInside : family⊆P.remaining)
      (blueCap : ∀ x∈P.remaining,(neighbours stock colour blue x).length≤1)
      (greenFree : ∀ x∈family,∀ a∈core,colour x a≠green) :
      ∀ u∈family,∀ v∈family,m≤(common stock colour red u v).length := by
    intro u hu v hv
    have budget := CliqueForestRedPools.common_red_budget colour red green blue rg rb gb stock u v
      (blueCap u (familyInside hu)) (blueCap v (familyInside hv))
    have first := CliqueForestRedPools.no_green_count colour green stock u (fun a ha => greenFree u hu a (inside ha))
    have last := CliqueForestRedPools.no_green_count colour green stock v (fun a ha => greenFree v hv a (inside ha))
    omega
  have weakPools (core stock firstFamily lastFamily : List (Fin N))
      (stockND : stock.Nodup) (inside : stock⊆core) (size : 2*m-8≤stock.length)
      (firstInside : firstFamily⊆P.remaining) (lastInside : lastFamily⊆P.remaining)
      (blueCap : ∀ x∈P.remaining,(neighbours stock colour blue x).length≤1)
      (greenFree : ∀ x∈lastFamily,∀ a∈core,colour x a≠green) :
      ∀ w∈firstFamily,(neighbours core colour green w).length≤1 →
        ∀ y∈lastFamily,m-1≤(common stock colour red w y).length := by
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
    commonX := normalPools A P.left X P.leftInside P.leftStock xInside P.leftBlue noGreenX
    commonY := normalPools B P.right Y P.rightInside P.rightStock yInside P.rightBlue noGreenY
    weakRight := weakPools B P.right X Y P.rightND P.rightInside P.rightStock xInside yInside P.rightBlue noGreenY
    weakLeft := weakPools A P.left Y X P.leftND P.leftInside P.leftStock yInside xInside P.leftBlue noGreenX }⟩

#print axioms Erdos556External.CliqueKernelPreparation.recruit
end Erdos556External.CliqueKernelPreparation
