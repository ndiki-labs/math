module
import all OddNextRich
import all OddFullShore
namespace Erdos556External.OddExactEnd
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z : Finset (V m)}

theorem rule34 (eq : m=16) (sym : ∀ x y,c x y=c y x)
    (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (wide : 48≤A.card) (large : 47≤B.card)
    (size : W.card=34) (stock : Z.card=34)
    (cost : (missing (colourGraph c sym b)).edgeCountIn W.toList≤99) : False := by
  let G := colourGraph c sym b
  let M := missing G
  have none (v : V m) (h : v∈W) (k : hits c b B v) : False := by
    obtain ⟨U,inside,nU,_,seen⟩ := force_adj L (by omega) (by omega) v h k
    have hi : U.card≤(W.filter (hits c b A)).card := Finset.card_le_card
      (fun w hw=>Finset.mem_filter.mpr ⟨L.sub (inside hw),(seen _ hw).1⟩)
    apply OddNext.rich eq sym L (by omega) (by omega) (.inl size) (by omega) v h k
    dsimp only
    constructor <;> intro <;> omega
  have high := OddFullShore.degrees sym L R (by omega) (by omega) (by omega) none
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<W.card by omega)
  let T := W.erase v
  have sz : T.card=33 := by unfold T;rw [Finset.card_erase_of_mem hv,size]
  have sub : T⊆W := Finset.erase_subset _ _
  have peeled : M.degreeIn T.toList v+M.edgeCountIn T.toList=M.edgeCountIn W.toList :=
    peel_out M W _ hv
  change M.edgeCountIn W.toList≤99 at cost
  refine OddNext.hamilton (b:=b) sym L.free eq T sz ?_ ?_
  · intro x hx
    have enough : m-4≤G.degreeIn W.toList x := high _ (sub hx)
    have part := degrees_partition G W.toList x
    have trimmed : W.toList.toFinset.filter (fun y=>x≠y)=W.erase x := by
      ext w
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_toList,Finset.mem_erase]
      exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
    rw [←W.nodup_toList.card_eq_countP (P:=fun y=>x≠y),trimmed,Finset.card_erase_of_mem (sub hx),size] at part
    change G.degreeIn W.toList x+M.degreeIn W.toList x=34-1 at part
    have mono : M.degreeIn T.toList x≤M.degreeIn W.toList x := by
      rw [degree_card,degree_card]
      exact Finset.card_le_card (Finset.filter_subset_filter _ sub)
    change M.degreeIn T.toList x≤22
    omega
  by_contra! many
  obtain ⟨U,inside,card⟩ := Finset.exists_subset_card_eq (show
    9≤(T.filter fun x=>16≤M.degreeIn T.toList x).card from many)
  have bounds : 9*16≤∑ x∈U,M.degreeIn T.toList x := by
    have sum : (∑ _∈U,16)≤∑ x∈U,M.degreeIn T.toList x :=
      Finset.sum_le_sum (fun _ h=>(Finset.mem_filter.mp (inside h)).2)
    simpa only [Finset.sum_const,smul_eq_mul,card] using sum
  have spend := OddBelow.sum_le M (inside.trans (Finset.filter_subset _ _))
  rw [card,show Nat.choose 9 2=36 by decide] at spend
  have total : 9*16≤M.edgeCountIn T.toList+36 := bounds.trans spend
  omega

#print axioms rule34
end Erdos556External.OddExactEnd
