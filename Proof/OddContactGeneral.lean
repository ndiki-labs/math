module
import all OddContactRate

/-! Christian Hissibini, private. Charge the incidence mass of a maximal
alternating path and a disjoint set of neighbours of its first vertex. -/
namespace Erdos556External.OddContactBound
open RamseyC9
open OddContactPath (Rim TriangleFree Fresh single pair rows bound weight)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L c) (tri : TriangleFree G L)

noncomputable def sum (A : Finset (Fin n)) := ∑ x∈A,weight R x

theorem sum_cap {A : Finset (Fin n)} {h} (each : ∀ x∈A,weight R x≤h) :
    sum R A≤A.card*h := by
  calc
    _ ≤ ∑ _∈A,h := Finset.sum_le_sum each
    _ = _ := by simp [smul_eq_mul]

theorem sum_floor {A : Finset (Fin n)} {h} (each : ∀ x∈A,h≤weight R x) :
    A.card*h≤sum R A := by
  calc
    _ = ∑ _∈A,h := by simp [smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum each

theorem sum_mono {A B : Finset (Fin n)} (sub : A⊆B) : sum R A≤sum R B :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)

theorem sum_drop {A S : Finset (Fin n)} (sub : S⊆A) :
    sum R (A\S)+sum R S=sum R A := Finset.sum_sdiff sub

structure Trail (A : Finset (Fin n)) (x : Fin n) (P : List (Fin n)) : Prop where
  start : x∈A
  shape : ∃ tail,P=x::tail
  nodup : P.Nodup
  clean : ∀ z∈P,Fresh R z
  chain : P.IsChain G.Adj
  short : P.length≤c
  many : P.length+1≤2*(A∩P.toFinset).card

theorem longest (A : Finset (Fin n)) (nonempty : A.Nonempty)
    (fresh : ∀ x∈A,Fresh R x) :
    ∃ x P,Trail R A x P ∧ ∀ y Q,Trail R A y Q→Q.length≤P.length := by
  classical
  obtain ⟨x,hx⟩:=nonempty
  let Pred (l : Nat) := ∃ y P,Trail R A y P ∧ P.length=l
  have small : 1≤c := by have := R.good;omega
  have first : Pred 1 := by
    refine ⟨x,[x],⟨hx,⟨[],rfl⟩,by simp,by simp [fresh x hx],by simp,small,?_⟩,rfl⟩
    have nz : 0<(A∩[x].toFinset).card:=Finset.card_pos.mpr ⟨x,by simp [hx]⟩
    simp only [List.length_singleton];omega
  obtain ⟨y,P,h,e⟩:=Nat.findGreatest_spec (P:=Pred) small first
  exact ⟨y,P,h,fun z Q hQ=>e.symm ▸ Nat.le_findGreatest (P:=Pred) hQ.short ⟨z,Q,hQ,rfl⟩⟩

theorem room {A : Finset (Fin n)} {x P} (T : Trail R A x P)
    (lo : 5≤c) (odd : c%2=1) (high : ∀ z∈A,cutoff c≤weight R z) :
    sum R (A∩P.toFinset)≤c ∧ P.length+2≤c := by
  let S := A∩P.toFinset
  have total : sum R S≤c := (sum_mono R Finset.inter_subset_right).trans
    (bound R P T.nodup T.clean T.chain T.short)
  have cost : S.card*cutoff c≤c :=
    (sum_floor R (A:=S) (fun z hz=>high z (Finset.mem_inter.mp hz).1)).trans total
  have width : P.length+1≤2*S.card:=T.many
  refine ⟨total,?_⟩
  have lim := three cost
  by_cases tiny : c≤6
  · have lower : 2≤cutoff c := by unfold cutoff; omega
    have tax := Nat.mul_le_mul_left S.card lower
    omega
  omega

theorem blocked {A : Finset (Fin n)} {x P} (T : Trail R A x P)
    (top : ∀ y Q,Trail R A y Q→Q.length≤P.length) (space : P.length+2≤c)
    (fresh : ∀ z∈A,Fresh R z)
    {y z : Fin n} (hy : Fresh R y) (out : y∉P) (left : G.Adj x y)
    (hz : z∈A) (right : G.Adj y z) : z∈P := by
  by_contra missed
  have diff : z≠y := by rintro rfl;exact G.loopless _ right
  have h : Trail R A z (z::y::P) := by
    refine ⟨hz,⟨_,rfl⟩,?_,?_,?_,by simp only [List.length_cons];omega,?_⟩
    · simp [T.nodup,diff,missed,out]
    · simp only [List.mem_cons];rintro w (rfl|rfl|hw)
      · exact fresh _ hz
      · exact hy
      exact T.clean _ hw
    · rw [List.isChain_cons_cons]
      refine ⟨G.symmetric right,?_⟩
      have ordered := T.chain
      obtain ⟨tail,rfl⟩:=T.shape
      exact List.isChain_cons_cons.mpr ⟨G.symmetric left,ordered⟩
    let S:=A∩P.toFinset
    have old : P.length+1≤2*S.card:=T.many
    have sub : insert z S⊆A∩(z::y::P).toFinset := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · simp [hz]
      obtain ⟨a,b⟩:=Finset.mem_inter.mp hw
      simp [a,b]
    have plus:=Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [S,missed] : z∉S)] at plus
    simp only [List.length_cons];omega
  have impossible:=top _ _ h
  simp at impossible

def Current (E A : Finset (Fin n)) :=
  A⊆E ∧ ∀ x∈A,cutoff c≤weight R x→∀ y∈E,G.Adj x y→y∈A

include tri

theorem charge (lo : 5≤c) (odd : c%2=1) (stock : 2*(c/4)+7≤d)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card)
    (A : Finset (Fin n)) (now : Current R E A)
    (need : ∃ x∈A,cutoff c≤weight R x) :
    ∃ D : Finset (Fin n),D⊆A ∧ D.Nonempty ∧ Current R E (A\D) ∧
      (d-c/4)*sum R D≤rate c d*D.card := by
  classical
  let H:=A.filter (fun x=>cutoff c≤weight R x)
  have present : H.Nonempty := by
    obtain ⟨x,hx,heavy⟩:=need
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,heavy⟩⟩
  have inH (x) (hx : x∈H) : Fresh R x := fresh x (now.1 (Finset.mem_filter.mp hx).1)
  have big (x) (hx : x∈H) : cutoff c≤weight R x := (Finset.mem_filter.mp hx).2
  obtain ⟨x,P,T,top⟩:=longest R H present inH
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
  have capY : sum R Y≤Y.card*a := by
    apply sum_cap
    intro y hy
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
  have pay := payment (c:=c) (d:=d) (a:=a) lo odd stock pos heavy boundX mass topMass capacity
    (by unfold a;omega) (by unfold a;omega) (by unfold a;omega)
  have same : sum R (S∪Y)=sum R S+sum R Y := Finset.sum_union disY
  rw [same,Finset.card_union_of_disjoint disY]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left capY _)).trans pay

theorem budget (lo : 5≤c) (odd : c%2=1) (stock : 2*(c/4)+7≤d)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    (d-c/4)*sum R E≤rate c d*E.card := by
  classical
  suffices ∀ A : Finset (Fin n),Current R E A → (d-c/4)*sum R A≤rate c d*A.card from
    this E ⟨Finset.Subset.refl _,fun _ _ _ _ h _=>h⟩
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro now
    by_cases need : ∃ x∈A,cutoff c≤weight R x
    · obtain ⟨D,sub,positive,later,cost⟩:=charge R tri lo odd stock E fresh degree A now need
      have smaller : A\D ⊂ A := by
        refine ⟨Finset.sdiff_subset,?_⟩
        obtain ⟨x,hx⟩:=positive
        exact fun h=>(Finset.mem_sdiff.mp (h (sub hx))).2 hx
      have paid:=ih (A\D) smaller later
      have amount:=sum_drop R sub
      have length : (A\D).card+D.card=A.card := by
        rw [Finset.card_sdiff_of_subset sub]
        exact Nat.sub_add_cancel (Finset.card_le_card sub)
      rw [←amount,←length,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add paid cost
    push Not at need
    have capped:=sum_cap R (A:=A) (h:=cutoff c-1) (fun z hz=>by have := need z hz;omega)
    have coeff : (d-c/4)*(cutoff c-1)≤rate c d := by
      unfold cutoff rate
      rw [Nat.add_sub_cancel,Nat.mul_comm]
      exact Nat.le_add_right _ _
    calc
      _ ≤ (d-c/4)*(A.card*(cutoff c-1)) := Nat.mul_le_mul_left _ capped
      _ = (d-c/4)*(cutoff c-1)*A.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ coeff

#print axioms budget
end Erdos556External.OddContactBound
