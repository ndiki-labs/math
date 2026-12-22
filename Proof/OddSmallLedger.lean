module
import all OddTightTrail
import all OddTightDeficit

namespace Erdos556External.OddSmallLedger
open RamseyC9
open OddContactTight (oriented rebate refund sparse product)
open OddContactPath (Fresh Rim single pair weight TriangleFree bound)
open OddContactBound (sum sum_floor sum_cap sum_mono cutoff room blocked Current)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L c) (tri : TriangleFree G L)

variable {u v b : Nat}

noncomputable def score (u v : Nat) (A : Finset (Fin n)) :=
  u*sum R A+v*rebate R A

def Applies (c d u v b : Nat) :=
  v≤u ∧ u*(c/4)≤b ∧
  ∀ {t w y a s : Nat}, 1≤t → cutoff c≤w → w+(t-1)*cutoff c≤s →
    s≤w+(t-1)*(c/2) → (t=2 → s≤2*w) →
    d≤w+(t-1)+y → w+a≤c/2 → a<cutoff c → s+a≤c →
      u*s+y*(u*a+v*(c/4-a))≤b*(t+y)

private theorem score_eq (A : Finset (Fin n)) :
    score R u v A=∑ x∈A,(u*weight R x+v*(c/4-weight R x)) := by
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  rfl

private theorem score_cap (A : Finset (Fin n)) (a : Nat)
    (each : ∀ x∈A,weight R x≤a) (small : a≤c/4) (order : v≤u) :
    score R u v A≤A.card*(u*a+v*(c/4-a)) := by
  rw [score_eq]
  calc
    _ ≤ ∑ _∈A,(u*a+v*(c/4-a)) := by
      apply Finset.sum_le_sum
      intro x hx
      have le := each x hx
      calc
        _ = u*weight R x+v*(a-weight R x)+v*(c/4-a) := by
          rw [add_assoc,←Nat.mul_add,show a-weight R x+(c/4-a)=c/4-weight R x by omega]
        _ ≤ u*weight R x+u*(a-weight R x)+v*(c/4-a) := by
          exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ order)) le_rfl
        _ = _ := by rw [←Nat.mul_add, Nat.add_sub_of_le le]
    _ = _ := by simp [smul_eq_mul]

include tri

theorem charge (lo : 5≤c) (odd : c%2=1) (model : Applies c d u v b)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card)
    (A : Finset (Fin n)) (now : Current R E A)
    (need : ∃ x∈A,cutoff c≤weight R x) :
    ∃ D : Finset (Fin n),D⊆A ∧ D.Nonempty ∧ Current R E (A\D) ∧
      score R u v D≤b*D.card := by
  classical
  let H:=A.filter (fun x=>cutoff c≤weight R x)
  have present : H.Nonempty := by
    obtain ⟨x,hx,heavy⟩:=need
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,heavy⟩⟩
  have inH (x) (hx : x∈H) : Fresh R x := fresh x (now.1 (Finset.mem_filter.mp hx).1)
  have big (x) (hx : x∈H) : cutoff c≤weight R x := (Finset.mem_filter.mp hx).2
  obtain ⟨x,P,T,top,sorted⟩:=oriented R tri H present inH big
  obtain ⟨total,space⟩:=room R T lo odd big
  let S := H∩P.toFinset
  let N := E.filter (fun y=>G.Adj x y)
  let Y := N\P.toFinset
  have hx:=T.start
  have xA : x∈A := (Finset.mem_filter.mp hx).1
  have xS : x∈S := Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (by
    obtain ⟨tail,h⟩:=T.shape;rw [h];simp)⟩
  have pos : 1≤S.card := Finset.card_pos.mpr ⟨x,xS⟩
  have heavy := big x hx
  have boundX := single R tri (inH x hx).1
  have each (y) (hy : y∈N) : weight R x+weight R y≤c/2 ∧ weight R y<cutoff c := by
    obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
    have sum2 := pair R tri (inH x hx) (fresh y mem) link
    refine ⟨sum2,?_⟩
    unfold cutoff at heavy ⊢
    omega
  have dis : Disjoint S N := by
    apply Finset.disjoint_left.mpr
    exact fun z hz mem=>Nat.not_lt.mpr (big z (Finset.mem_inter.mp hz).1) (each z mem).2
  have yN : Y⊆N := Finset.sdiff_subset
  have disY := dis.mono_right yN
  have apart : S∪Y⊆A := by
    intro z hz
    rcases Finset.mem_union.mp hz with inS|inY
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp inS).1).1
    obtain ⟨external,link⟩:=Finset.mem_filter.mp (yN inY)
    exact now.2 _ xA heavy _ external link
  refine ⟨S∪Y,apart,⟨x,Finset.mem_union_left _ xS⟩,?_,?_⟩
  · refine ⟨Finset.sdiff_subset.trans now.1,?_⟩
    intro z hz thick y member e
    obtain ⟨zA,out⟩:=Finset.mem_sdiff.mp hz
    have zH : z∈H := Finset.mem_filter.mpr ⟨zA,thick⟩
    refine Finset.mem_sdiff.mpr ⟨now.2 _ zA thick _ member e,?_⟩
    intro closed
    rcases Finset.mem_union.mp closed with inS|inY
    · have large:=big y (Finset.mem_inter.mp inS).1
      have collision:=pair R tri (inH z zH) (fresh y member) e
      unfold cutoff at large thick
      omega
    obtain ⟨inN,miss⟩:=Finset.mem_sdiff.mp inY
    have zP := blocked R T top space inH (fresh y member) (fun h=>miss (List.mem_toFinset.mpr h))
      (Finset.mem_filter.mp inN).2 zH (G.symmetric e)
    exact out (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨zH,List.mem_toFinset.mpr zP⟩))
  have capacity : d≤weight R x+(S.card-1)+Y.card := by
    have sub : S∪(N∩P.toFinset)⊆P.toFinset :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have count:=Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint (dis.mono_right Finset.inter_subset_left),
      List.toFinset_card_of_nodup T.nodup] at count
    have totalN : Y.card+(N∩P.toFinset).card=N.card := Finset.card_sdiff_add_card_inter N _
    have high : d≤weight R x+N.card:=degree x (now.1 xA)
    have limit : P.length+1≤2*S.card:=T.many
    omega
  have mass : weight R x+(S.card-1)*cutoff c ≤ sum R S := by
    have base := sum_floor R (A:=S.erase x) (h:=cutoff c)
      (fun z hz=>big z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1)
    rw [Finset.card_erase_of_mem xS] at base
    unfold sum at *
    rw [←Finset.add_sum_erase S (weight R) xS]
    exact Nat.add_le_add_left base _
  have topMass : sum R S≤weight R x+(S.card-1)*(c/2) := by
    have base := sum_cap R (A:=S.erase x) (h:=c/2)
      (fun z hz=>single R tri (inH z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1).1)
    rw [Finset.card_erase_of_mem xS] at base
    unfold sum at *
    rw [←Finset.add_sum_erase S (weight R) xS]
    exact Nat.add_le_add_left base _
  let a:=min (cutoff c-1) (min (c/2-weight R x) (c-sum R S))
  have capY (y) (hy : y∈Y) : weight R y≤a := by
    obtain ⟨h,off⟩:=Finset.mem_sdiff.mp hy
    obtain ⟨member,e⟩:=Finset.mem_filter.mp h
    have p : weight R x+weight R y≤c/2 ∧ weight R y<cutoff c:=each y h
    have outside : y∉P := fun present=>off (List.mem_toFinset.mpr present)
    have clean : ∀ z∈y::P,Fresh R z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|old
      · exact fresh _ member
      exact T.clean _ old
    have ordered : (y::P).IsChain G.Adj := by
      have q:=T.chain
      obtain ⟨tail,rfl⟩:=T.shape
      exact List.isChain_cons_cons.mpr ⟨G.symmetric e,q⟩
    have full:=bound R _ (List.nodup_cons.mpr ⟨outside,T.nodup⟩) clean ordered (by simp;omega)
    rw [List.toFinset_cons,Finset.sum_insert off] at full
    have subset : sum R S ≤ ∑ z∈P.toFinset,weight R z := sum_mono R Finset.inter_subset_right
    dsimp only [a]
    omega
  have full : sum R S≤c:=total
  have cutoffPos : 1≤cutoff c:=by unfold cutoff;omega
  have pay := model.2.2 pos heavy mass topMass sorted capacity
    (show weight R x+a≤c/2 by unfold a;omega) (by unfold a;omega) (by unfold a;omega)
  have scoreS : score R u v S=u*sum R S := by
    have nil : rebate R S=0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have limit:=big z (Finset.mem_inter.mp hz).1
      unfold cutoff at limit
      omega
    rw [score,nil,Nat.mul_zero,Nat.add_zero]
  have same : score R u v (S∪Y)=score R u v S+score R u v Y := by
    simp only [score_eq,Finset.sum_union disY]
  have small : a≤c/4 := by unfold a cutoff;omega
  have cap := score_cap R Y a capY small model.1
  rw [same,scoreS,Finset.card_union_of_disjoint disY]
  exact (Nat.add_le_add le_rfl cap).trans pay

theorem budget (lo : 5≤c) (odd : c%2=1) (model : Applies c d u v b)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    score R u v E≤b*E.card := by
  classical
  suffices ∀ A : Finset (Fin n),Current R E A → score R u v A≤b*A.card from
    this E ⟨Finset.Subset.refl _,fun _ _ _ _ h _=>h⟩
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro now
    by_cases need : ∃ x∈A,cutoff c≤weight R x
    · obtain ⟨D,sub,positive,later,cost⟩:=charge R tri lo odd model E fresh degree A now need
      have smaller : A\D ⊂ A := by
        refine ⟨Finset.sdiff_subset,?_⟩
        obtain ⟨x,hx⟩:=positive
        exact fun h=>(Finset.mem_sdiff.mp (h (sub hx))).2 hx
      have paid:=ih (A\D) smaller later
      have amount : score R u v (A\D)+score R u v D=score R u v A := by
        simp only [score_eq]
        exact Finset.sum_sdiff sub
      have length : (A\D).card+D.card=A.card := by
        rw [Finset.card_sdiff_of_subset sub]
        exact Nat.sub_add_cancel (Finset.card_le_card sub)
      rw [←amount,←length,Nat.mul_add]
      exact Nat.add_le_add paid cost
    push Not at need

    have capped:=score_cap R A (c/4) (fun z hz=>by have := need z hz;unfold cutoff at this;omega)
      (Nat.le_refl _) model.1
    rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero,Nat.mul_comm] at capped
    exact capped.trans (Nat.mul_le_mul_right _ model.2.1)

#print axioms budget
end Erdos556External.OddSmallLedger
