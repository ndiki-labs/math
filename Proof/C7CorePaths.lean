module
import all C7CoreContacts
namespace Erdos556External.C7CorePaths
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts
open C7OrderFourteenMinimum (degree)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {m : Nat} {G : Graph m} {A B : Finset (Fin m)} {x y : Fin m}

def Long (G : Graph m) (A B : Finset (Fin m)) (x y w : Fin m) : Prop :=
  ∃ b c a,b∈B ∧ c∈B ∧ a∈A ∧ b≠c ∧ b≠w ∧ c≠w ∧ a≠x ∧ a≠y ∧
    G.Adj x b ∧ G.Adj b a ∧ G.Adj c a ∧ G.Adj y c

theorem witness {w b c : Fin m} (hb : b∈contacts G B x) (hc : c∈contacts G B y)
    (bw : b≠w) (cw : c≠w) (bc : b≠c) (none : ¬Long G A B x y w) :
    contacts G A b ∩ contacts G A c ⊆ {x,y} := by
  intro a ha
  obtain ⟨left,right⟩ := Finset.mem_inter.mp ha
  obtain ⟨aA,ba⟩ := member.mp left
  have ca := (member.mp right).2
  obtain ⟨bB,xb⟩ := member.mp hb
  obtain ⟨cB,yc⟩ := member.mp hc
  by_contra miss
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  exact none ⟨b,c,a,bB,cB,aA,bc,bw,cw,miss.1,miss.2,xb,ba,ca,yc⟩

theorem common_small {w : Fin m} (s : Shore G A B) (large : 13≤m)
    (small : A.card≤11) (none : ¬Long G A B x y w) :
    ((contacts G B x ∩ contacts G B y).erase w).card≤2 := by
  let U := (contacts G B x ∩ contacts G B y).erase w
  let L (b : Fin m) := contacts G A b \ {x,y}
  have sep : (↑U : Set (Fin m)).PairwiseDisjoint L := by
    intro b hb c hc bc
    obtain ⟨bw,ib⟩ := Finset.mem_erase.mp hb
    obtain ⟨cw,ic⟩ := Finset.mem_erase.mp hc
    apply Finset.disjoint_left.mpr
    intro a left right
    obtain ⟨e,away⟩ := Finset.mem_sdiff.mp left
    have f := (Finset.mem_sdiff.mp right).1
    exact away (witness (Finset.mem_inter.mp ib).1 (Finset.mem_inter.mp ic).2 bw cw bc none
      (Finset.mem_inter.mpr ⟨e,f⟩))
  have part : U.biUnion L ⊆ A := by
    intro a ha
    obtain ⟨b,_,e⟩ := Finset.mem_biUnion.mp ha
    exact (member.mp (Finset.mem_sdiff.mp e).1).1
  have low (b : Fin m) (hb : b∈U) : cutoff m-2≤(L b).card := by
    have mem := (member.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hb).2).1).1
    have hi := s.high b
    have up := card_pair x y
    have inc : contacts G A b ⊆ (contacts G A b \ {x,y}) ∪ {x,y} := by
      intro a ha
      by_cases j : a∈({x,y} : Finset (Fin m))
      · exact Finset.mem_union.mpr (Or.inr j)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,j⟩))
    have split := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    rw [degree_contacts (flip s) mem] at split
    unfold L
    omega
  have bound := Finset.card_le_card part
  rw [Finset.card_biUnion sep] at bound
  have total := Finset.sum_le_sum (s:=U) low
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at total
  have limits := major s large small
  have bo : 6≤cutoff m ∨ A.card≤8 := by
    have := sizes s
    have := minSide (flip s)
    unfold cutoff at *
    split_ifs at * <;> omega
  change U.card≤2
  by_contra! extra
  have budget := Nat.mul_le_mul_right (cutoff m-2) extra
  omega

theorem route (s : Shore G A B) (small : A.card≤11) (hx : x∈A) (hy : y∈A) (w : Fin m) :
    Long G A B x y w := by
  by_contra none
  let U := contacts G B x
  let V := contacts G B y
  by_cases eq : m=12
  · obtain ⟨b,c,hb,hc,bw,cw,bc⟩ := pick_pair (enough s hx) (enough s hy) w
    have lim := Finset.card_le_card (witness hb hc bw cw bc none)
    have high := small_common (flip s) eq (member.mp hb).1 (member.mp hc).1
    have := card_pair x y
    omega
  have higher := s.size
  have gt : 13≤m := by omega
  have low := major s gt small
  have scarce := common_small s gt small none
  have cap : (U ∩ V).card≤3 := by
    have paid := Finset.card_le_card (show U ∩ V ⊆ insert w ((U ∩ V).erase w) from
      fun a ha=>by
        by_cases hit : a=w
        · exact Finset.mem_insert.mpr (Or.inl hit)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hit,ha⟩)))
    have := Finset.card_insert_le w ((U ∩ V).erase w)
    change ((U ∩ V).erase w).card≤2 at scarce
    omega
  have lim : (insert w (U ∩ V)).card≤4 := by
    have := Finset.card_insert_le w (U ∩ V)
    omega
  have du : cutoff m≤U.card := by unfold U;rw [degree_contacts s hx];exact s.high _
  have dv : cutoff m≤V.card := by unfold V;rw [degree_contacts s hy];exact s.high _
  obtain ⟨b,hb,nb⟩ := fresh (D:=insert w (U ∩ V)) (U:=U) (by omega)
  obtain ⟨c,hc,nc⟩ := fresh (D:=insert w (U ∩ V)) (U:=V) (by omega)
  simp only [Finset.mem_insert,Finset.mem_inter,not_or] at nb nc
  have bv : b∉V := fun h=>nb.2 ⟨hb,h⟩
  have cu : c∉U := fun h=>nc.2 ⟨h,hc⟩
  have bc : b≠c := fun e=>bv (e.symm ▸ hc)
  obtain ⟨mb,_⟩ := member.mp hb
  obtain ⟨mc,_⟩ := member.mp hc
  obtain ⟨a,_,ba,ca⟩ := overlap (flip s) small mb mc
  have pair := witness hb hc nb.1 nc.1 bc none
  have aA : a∈A := by
    have any : a∈A∪B := s.cover ▸ Finset.mem_univ a
    exact (Finset.mem_union.mp any).resolve_right (fun aa=>s.right _ mb _ aa ba)
  have e := pair (Finset.mem_inter.mpr ⟨member.mpr ⟨aA,ba⟩,member.mpr ⟨aA,ca⟩⟩)
  rcases Finset.mem_insert.mp e with rfl|h
  · exact cu (member.mpr ⟨mc,G.symmetric ca⟩)
  obtain rfl := Finset.mem_singleton.mp h
  exact bv (member.mpr ⟨mb,G.symmetric ba⟩)

#print axioms route
end Erdos556External.C7CorePaths
