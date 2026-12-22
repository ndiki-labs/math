module
import all C13BalancedKernel
import all C13NearCliques
import all C13StableKernelLargeSide
import all C13BipartiteBlock
import all Erdos556External.OddTwoColourStability

/-! Christian Hissibini, private. Exclude a stable of size 22 in
an actual colour of K49. This supplies the preliminary cap used by
the two asymmetric kernels of size 21. -/
namespace Erdos556External.C13StableCapTwentyOne

open Erdos556 C13BipartiteBlock
set_option autoImplicit false

private theorem two_green {N : Nat} (colour : EdgeColouring N) (green : Fin 3)
    (q : Fin N) (B : List (Fin N)) (nd : B.Nodup) (room : 3≤B.length)
    (atMostOne : ∀ x∈B,∀ y∈B,colour q x≠green → colour q y≠green → x=y) :
    ∃ v∈B,∃ w∈B,v≠w ∧ colour q v=green ∧ colour q w=green := by
  classical
  let x := B[0]'(by omega)
  let y := B[1]'(by omega)
  let z := B[2]'(by omega)
  have hx : x∈B := List.getElem_mem _
  have hy : y∈B := List.getElem_mem _
  have hz : z∈B := List.getElem_mem _
  let f := BoolDomainTransport.label B
  have once := BoolDomainTransport.label_injective B nd
  have xy : x≠y := by
    intro eq
    have index := congrArg Fin.val (once (show f ⟨0,by omega⟩=f ⟨1,by omega⟩ from eq))
    change (0 : Nat)=1 at index
    omega
  have xz : x≠z := by
    intro eq
    have index := congrArg Fin.val (once (show f ⟨0,by omega⟩=f ⟨2,by omega⟩ from eq))
    change (0 : Nat)=2 at index
    omega
  have yz : y≠z := by
    intro eq
    have index := congrArg Fin.val (once (show f ⟨1,by omega⟩=f ⟨2,by omega⟩ from eq))
    change (1 : Nat)=2 at index
    omega
  by_cases gx : colour q x=green
  · by_cases gy : colour q y=green
    · exact ⟨x,hx,y,hy,xy,gx,gy⟩
    exact ⟨x,hx,z,hz,xz,gx,by by_contra gz;exact yz (atMostOne y hy z hz gy gz)⟩
  exact ⟨y,hy,z,hz,yz,
    by by_contra gy;exact xy (atMostOne x hx y hy gx gy),
    by by_contra gz;exact xz (atMostOne x hx z hz gx gz)⟩

theorem stable_cap (colour : EdgeColouring 49) (symmetric : ∀ x y,colour x y=colour y x)
    (avoid : ¬MonochromaticCycle 13 colour) (red : Fin 3) :
    StableCap (RamseyC9.colourGraph colour symmetric red) 21 := by
  classical
  intro W stable
  by_contra! large
  let host := W.toList.take 22
  have hostSize : host.length=22 := by
    simp only [host,List.length_take,Finset.length_toList,Nat.min_eq_left (show 22≤W.card by omega)]
  have hostND : host.Nodup := W.nodup_toList.take
  have safe (x : Fin 49) (hx : x∈host) (y : Fin 49) (hy : y∈host) (different : x≠y) :
      colour x y≠red := fun edge=>
    stable x (Finset.mem_toList.mp (List.mem_of_mem_take hx))
      y (Finset.mem_toList.mp (List.mem_of_mem_take hy)) ⟨different,edge⟩
  obtain ⟨green,blue,rg,rb,gb⟩ : ∃ g b : Fin 3,red≠g ∧ red≠b ∧ g≠b :=
    (by decide +kernel : ∀ r : Fin 3,∃ g b : Fin 3,r≠g ∧ r≠b ∧ g≠b) red
  have palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=green ∨ colour x y=blue := by
    intro x hx y hy ne
    exact (CliqueKernelClosure.colour_palette red green blue (colour x y) rg rb gb).resolve_left
      (safe x hx y hy ne)
  have extend (green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
      (A B : List (Fin 49)) (q : Fin 49)
      (aND : A.Nodup) (bND : B.Nodup) (apart : ∀ a∈A,∀ b∈B,a≠b)
      (aSize : A.length=9) (bSize : B.length=12)
      (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
      (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
      (cut : ∀ x∈A,∀ y∈B,colour x y=green)
      (outA : q∉A) (outB : q∉B)
      (noRedA : ∀ x∈A,colour q x≠red) (noRedB : ∀ y∈B,colour q y≠red) :
      MonochromaticCycle 13 colour := by
    obtain ⟨nd,clique,limited⟩ := C13StableKernelLargeSide.reinsert colour symmetric
      red green blue rg rb gb A B aND bND (by omega) bSize apart aClique bClique cut
      q outA outB noRedA noRedB avoid
    have separation (x : Fin 49) (hx : x∈q::A) (y : Fin 49) (hy : y∈B) : x≠y := by
      rcases List.mem_cons.mp hx with rfl|old
      · exact fun eq=>outB (eq.symm ▸ hy)
      exact apart x old y hy
    exact C13NearCliques.cycle (by decide) colour symmetric red green blue rg rb gb
      q A B nd bND separation (by simp [aSize]) (by omega) clique bClique cut
      (two_green colour green q B bND (by omega) limited)
  have dispatch (green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
      (P : OddTwoColourStability.Partition 6 colour blue green host) :
      MonochromaticCycle 13 colour := by
    have total := P.order
    have few := P.fewOmitted
    have lu := P.leftUpper
    have ru := P.rightUpper
    have ⟨pairND,_,apartQ⟩ := List.nodup_append.mp P.distinct
    have ⟨lND,rND,apart⟩ := List.nodup_append.mp pairND
    by_cases fits : 10≤P.left.length ∧ 10≤P.right.length
    · exact C13BalancedKernel.cycle_of_complete_cut (by decide) colour symmetric red green blue rg rb gb
        P.left P.right lND rND apart ⟨fits.1,lu⟩ ⟨fits.2,ru⟩ P.leftClique P.rightClique P.cut
    have one : P.omitted.length=1 := by omega
    let q := P.omitted[0]'(by omega)
    have hq : q∈P.omitted := List.getElem_mem _
    have qHost : q∈host := (P.covers q).mpr (List.mem_append_right _ hq)
    have lOut : q∉P.left := fun h=>apartQ q (List.mem_append_left _ h) q hq rfl
    have rOut : q∉P.right := fun h=>apartQ q (List.mem_append_right _ h) q hq rfl
    have lSafe (x : Fin 49) (hx : x∈P.left) : colour q x≠red :=
      safe q qHost x ((P.covers x).mpr (List.mem_append_left _ (List.mem_append_left _ hx)))
        (fun eq=>lOut (eq.symm ▸ hx))
    have rSafe (x : Fin 49) (hx : x∈P.right) : colour q x≠red :=
      safe q qHost x ((P.covers x).mpr (List.mem_append_left _ (List.mem_append_right _ hx)))
        (fun eq=>rOut (eq.symm ▸ hx))
    by_cases small : P.left.length=9
    · exact extend green blue rg rb gb P.left P.right q lND rND apart
        small (by omega) P.leftClique P.rightClique P.cut lOut rOut lSafe rSafe
    exact extend green blue rg rb gb P.right P.left q rND lND (fun x hx y hy=>(apart y hy x hx).symm)
      (by omega) (by omega) P.rightClique P.leftClique (fun x hx y hy=>(symmetric x y).trans (P.cut y hy x hx))
      rOut lOut rSafe lSafe
  rcases OddTwoColourStability.recruit (m:=6) (by decide) colour symmetric green blue gb
    host hostND (by omega) palette avoid with first|second
  · obtain ⟨P⟩ := first
    exact avoid (dispatch blue green rb rg gb.symm P)
  obtain ⟨P⟩ := second
  exact avoid (dispatch green blue rg rb gb P)

set_option pp.fullNames true in
#check @stable_cap
#print axioms stable_cap
end Erdos556External.C13StableCapTwentyOne
