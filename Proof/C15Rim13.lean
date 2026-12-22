module
import all C15RimSupport
import all OddContactInner

namespace Erdos556External.C15Rim13
open RamseyC9
open OddContactPath (Fresh Rim single pair weight TriangleFree bound)
open OddContactBound (sum sum_floor sum_cap sum_mono cutoff room blocked Current)
open C15RimSupport (score rebate refund oriented)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {n d : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L 13) (tri : TriangleFree G L)

private theorem payment {a t w y s : Nat}
    (positive : 1≤t) (minimum : 4≤w) (mass : w+(t-1)*4≤s)
    (cap : s≤w+(t-1)*6) (ordered : t=2 → s≤2*w)
    (volume : 11≤w+(t-1)+y) (pair : w+a≤6) (path : s+a≤13) :
    2*s+y*(3+a)≤6*(t+y) := by
  have h : t=2 → s≤2*w := ordered
  have h2 : t=1 → s≤w := by intro he;subst t;omega
  have small : a=0 ∨ a=1 ∨ a=2:=by omega
  rcases small with rfl|rfl|rfl <;> omega


private def Tall (A : Finset (Fin n)) (P : List (Fin n)) :=
  P.Nodup ∧ (∀ z∈P,z∈A) ∧ P.IsChain G.Adj ∧ P.length≤13

theorem sparse (A : Finset (Fin n)) (nonempty : A.Nonempty)
    (fresh : ∀ x∈A,Fresh R x) (high : ∀ x∈A,13/4≤weight R x) :
    ∃ x∈A, (A.filter (fun y=>G.Adj x y)).card≤3 := by
  classical
  let pred (l : Nat) := ∃ P : List (Fin n), Tall (G:=G) A P ∧ P.length=l
  obtain ⟨v,hv⟩:=nonempty
  have start : pred 1 := ⟨[v],⟨by simp,by simp [hv],by simp,by simp <;> omega⟩,rfl⟩
  obtain ⟨P,⟨nd,inside,chain,room⟩,eq⟩:=Nat.findGreatest_spec (P:=pred) (n:=13) (by omega : 1≤13) start
  have short : P.length≤4 := by
    have pay : sum R P.toFinset≤13:=OddContactPath.bound R P nd
      (fun x hx=>fresh x (inside x hx)) chain room
    have tax := (sum_floor R (A:=P.toFinset) (fun x hx=>high x (inside x (List.mem_toFinset.mp hx)))).trans pay
    rw [List.toFinset_card_of_nodup nd] at tax
    by_contra exceed
    have h:=Nat.mul_le_mul_right (13/4) (by omega : 5≤P.length)
    omega
  have pos : 1≤P.length := eq.symm ▸ Nat.le_findGreatest (P:=pred) (by omega) start
  cases P with
  | nil => simp at pos
  | cons x tail =>
    refine ⟨x,inside x List.mem_cons_self,?_⟩
    have inc : A.filter (fun y=>G.Adj x y)⊆tail.toFinset := by
      intro y hy
      obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
      have diff : y≠x:=by rintro rfl;exact G.loopless _ link
      by_contra absence
      have miss : y∉x::tail := fun h=> (List.mem_cons.mp h).elim diff (fun hit=>absence (List.mem_toFinset.mpr hit))
      have better : pred (x::tail).length.succ := by
        refine ⟨y::x::tail,⟨List.nodup_cons.mpr ⟨miss,nd⟩,?_,List.isChain_cons_cons.mpr
          ⟨G.symmetric link,chain⟩,?_⟩,rfl⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|old
          · exact mem
          exact inside z old
        · rw [List.length_cons]
          omega
      have bad := Nat.le_findGreatest (P:=pred) (n:=13) (by omega) better
      omega
    have le := Finset.card_le_card inc
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mp nd).2] at le
    rw [List.length_cons] at short
    omega


private theorem score_eq (A : Finset (Fin n)) :
    score R A=∑ x∈A,(2*weight R x+(13/4-weight R x)) := by
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

private theorem score_cap (A : Finset (Fin n)) (a : Nat)
    (each : ∀ x∈A,weight R x≤a) (small : a≤13/4) : score R A≤A.card*(13/4+a) := by
  rw [score_eq]
  calc
    _ ≤ ∑ _∈A,(13/4+a) := Finset.sum_le_sum (fun x hx=>by have := each x hx;omega)
    _ = _ := by simp [smul_eq_mul]

include tri

theorem charge (stock : 11≤d)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card)
    (A : Finset (Fin n)) (now : Current R E A)
    (need : ∃ x∈A,cutoff 13≤weight R x) :
    ∃ D : Finset (Fin n),D⊆A ∧ D.Nonempty ∧ Current R E (A\D) ∧
      score R D≤6*D.card := by
  classical
  let H:=A.filter (fun x=>cutoff 13≤weight R x)
  have present : H.Nonempty := by
    obtain ⟨x,hx,heavy⟩:=need
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,heavy⟩⟩
  have inH (x) (hx : x∈H) : Fresh R x := fresh x (now.1 (Finset.mem_filter.mp hx).1)
  have big (x) (hx : x∈H) : cutoff 13≤weight R x := (Finset.mem_filter.mp hx).2
  obtain ⟨x,P,T,top,sorted⟩:=oriented R tri H present inH big
  obtain ⟨total,space⟩:=room R T (by decide) (by decide) big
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
  have each (y) (hy : y∈N) : weight R x+weight R y≤13/2 ∧ weight R y<cutoff 13 := by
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
  have mass : weight R x+(S.card-1)*cutoff 13 ≤ sum R S := by
    have base := sum_floor R (A:=S.erase x) (h:=cutoff 13)
      (fun z hz=>big z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1)
    rw [Finset.card_erase_of_mem xS] at base
    unfold sum at *
    rw [←Finset.add_sum_erase S (weight R) xS]
    exact Nat.add_le_add_left base _
  have topMass : sum R S≤weight R x+(S.card-1)*(13/2) := by
    have base := sum_cap R (A:=S.erase x) (h:=13/2)
      (fun z hz=>single R tri (inH z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1).1)
    rw [Finset.card_erase_of_mem xS] at base
    unfold sum at *
    rw [←Finset.add_sum_erase S (weight R) xS]
    exact Nat.add_le_add_left base _
  let a:=min (cutoff 13-1) (min (13/2-weight R x) (13-sum R S))
  have capY (y) (hy : y∈Y) : weight R y≤a := by
    obtain ⟨h,off⟩:=Finset.mem_sdiff.mp hy
    obtain ⟨member,e⟩:=Finset.mem_filter.mp h
    have p : weight R x+weight R y≤13/2 ∧ weight R y<cutoff 13:=each y h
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
    have full:=bound R _ (List.nodup_cons.mpr ⟨outside,T.nodup⟩) clean ordered (by simp <;> omega)
    rw [List.toFinset_cons,Finset.sum_insert off] at full
    have subset : sum R S ≤ ∑ z∈P.toFinset,weight R z := sum_mono R Finset.inter_subset_right
    dsimp only [a]
    omega
  have full : sum R S≤13:=total
  have cutoffPos : 1≤cutoff 13:=by unfold cutoff;omega
  have pay := payment (a:=a) (y:=Y.card) pos heavy mass topMass sorted (by omega)
    (by unfold a;omega) (by unfold a;omega)
  have scoreS : score R S=2*sum R S := by
    have nil : rebate R S=0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have limit:=big z (Finset.mem_inter.mp hz).1
      unfold cutoff at limit
      omega
    rw [score,nil,Nat.add_zero]
  have same : score R (S∪Y)=score R S+score R Y := by
    simp only [score_eq,Finset.sum_union disY]
  have small : a≤13/4 := by unfold a cutoff;omega
  have cap := score_cap R Y a capY small
  rw [same,scoreS,Finset.card_union_of_disjoint disY]
  exact (Nat.add_le_add_left cap _).trans pay

theorem budget (stock : 11≤d)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    score R E≤6*E.card := by
  classical
  suffices ∀ A : Finset (Fin n),Current R E A → score R A≤6*A.card from
    this E ⟨Finset.Subset.refl _,fun _ _ _ _ h _=>h⟩
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro now
    by_cases need : ∃ x∈A,cutoff 13≤weight R x
    · obtain ⟨D,sub,positive,later,cost⟩:=charge R tri stock E fresh degree A now need
      have smaller : A\D ⊂ A := by
        refine ⟨Finset.sdiff_subset,?_⟩
        obtain ⟨x,hx⟩:=positive
        exact fun h=>(Finset.mem_sdiff.mp (h (sub hx))).2 hx
      have paid:=ih (A\D) smaller later
      have amount : score R (A\D)+score R D=score R A := by
        simp only [score_eq]
        exact Finset.sum_sdiff sub
      have length : (A\D).card+D.card=A.card := by
        rw [Finset.card_sdiff_of_subset sub]
        exact Nat.sub_add_cancel (Finset.card_le_card sub)
      rw [←amount,←length,Nat.mul_add]
      exact Nat.add_le_add paid cost
    push Not at need

    have capped:=score_cap R A (13/4) (fun z hz=>by have := need z hz;unfold cutoff at this;omega)
      (Nat.le_refl _)
    rw [Nat.mul_comm]
    exact capped

theorem outerCost (stock : 11≤d)
    (E : Finset (Fin n)) (nonempty : E.Nonempty) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    sum R E+(d-3)/2≤3*E.card := by
  by_cases active : ∃ x∈E,4≤weight R x
  · obtain ⟨x,hx,tall⟩:=active
    let N := E.filter (fun y=>G.Adj x y)
    have deg : d≤weight R x+N.card := degree x hx
    let g:=weight R x-3
    have pay : N.card*g≤rebate R E := by
      apply refund R (Finset.filter_subset _ _)
      intro y hy
      obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
      have lim:=pair R tri (fresh x hx) (fresh y mem) link
      unfold g;omega
    have top := single R tri (fresh x hx).1
    have total := budget R tri stock E fresh degree
    unfold score at total
    have options : g=1 ∨ g=2 ∨ g=3 := by unfold g;omega
    have need : d≤N.card+g+3 := by unfold g;omega
    rcases options with h|h|h <;> rw [h] at pay need <;> omega
  push Not at active
  let A:=E.filter (fun x=>3≤weight R x)
  obtain ⟨x,hx,cap⟩ : ∃ x∈E,(A.filter (fun y=>G.Adj x y)).card≤3 := by
    by_cases existsTall : A.Nonempty
    · obtain ⟨x,xa,limit⟩:=sparse R A existsTall
        (fun x hx=>fresh x (Finset.mem_filter.mp hx).1) (fun _ h=>(Finset.mem_filter.mp h).2)
      exact ⟨x,(Finset.mem_filter.mp xa).1,limit⟩
    obtain ⟨x,xe⟩:=nonempty
    exact ⟨x,xe,by simp [Finset.not_nonempty_iff_eq_empty.mp existsTall]⟩
  let N := E.filter (fun y=>G.Adj x y)
  have deg : d≤weight R x+N.card := degree x hx
  have pay : (N\A).card*1≤rebate R E := by
    apply refund R (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    intro y hy
    obtain ⟨mem,out⟩:=Finset.mem_sdiff.mp hy
    have below : ¬3≤weight R y := fun ge=>out (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,ge⟩)
    omega
  have bound : (N∩A).card≤3 := by
    refine (Finset.card_le_card ?_).trans cap
    intro y hy
    obtain ⟨mem,inA⟩:=Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨inA,(Finset.mem_filter.mp mem).2⟩
  have eq : sum R E+rebate R E=3*E.card := by
    unfold sum rebate
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _∈E,3 := Finset.sum_congr rfl (fun y hy=>by have := active y hy;omega)
      _ = _ := by simp [smul_eq_mul,Nat.mul_comm]
  have := Finset.card_sdiff_add_card_inter N A
  have xSmall := active x hx
  omega

#print axioms outerCost
end Erdos556External.C15Rim13

namespace Erdos556External.C15Rim13
open OddContactBound (sum)
open OddContactStrong (inner)
open Erdos556 RamseyC9
open OddContactPath (Rim TriangleFree Fresh single pair rows weight Has)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

variable {n d : Nat} {G : Graph n} {L : List (Fin n)}

theorem bound (cap : Nat→Nat) (once : L.Nodup) (minimum : ∀ x∈L,d≤G.degreeIn L x)
    (proper : ∀ U : List (Fin n), U.Nodup → U.length<L.length → G.edgeCountIn U≤cap U.length)
    (tri : TriangleFree G L) (R : Rim G L 13) (stock : 11≤d) (big : 13<L.length) :
    G.edgeCountIn L+(d-3)/2 ≤ cap (L.length-13)+37+3*(L.length-13) := by
  classical
  let X:=(List.finRange 13).map R.C
  let U:=L.filter (fun x=>decide (x∉X))
  have xnd : X.Nodup := (List.nodup_finRange _).map R.once
  have und : U.Nodup := once.filter _
  have ext (x : Fin n) : x∈U ↔ x∈L ∧ x∉X := by simp [U]
  have inX (i : Fin 13) : R.C i∈X := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have fresh (x) (mem : x∈U.toFinset) : Fresh R x := by
    obtain ⟨old,off⟩:=(ext x).mp (List.mem_toFinset.mp mem)
    exact ⟨old,fun i h=>off (h.symm ▸ inX i)⟩
  have part : (U++X).Perm L := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨und,xnd,fun x hx _ hy eq=>(ext x |>.mp hx).2 (eq.symm ▸ hy)⟩) once).mpr
    intro x
    rw [List.mem_append,ext]
    constructor
    · rintro (h|h)
      · exact h.1
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
      exact R.inside _
    intro h
    by_cases here:x∈X
    · exact Or.inr here
    exact Or.inl ⟨h,here⟩
  have cyl : X.length=13 := by simp [X]
  have order := part.length_eq
  rw [List.length_append,cyl] at order
  have card : U.toFinset.card=L.length-13 := by
    rw [List.toFinset_card_of_nodup und];omega
  have rows (x : Fin n) : G.degreeIn X x=weight R x := by
    rw [Graph.degreeIn,List.countP_map]
    unfold weight OddContactPath.rows
    rw [←List.toFinset_finRange]
    exact (List.nodup_finRange _).card_eq_countP.symm
  have degrees (x) (mem : x∈U.toFinset) :
      d≤weight R x+(U.toFinset.filter (fun y=>G.Adj x y)).card := by
    have large:=minimum x (fresh x mem).1
    have full : G.degreeIn L x=G.degreeIn (U++X) x:=part.symm.countP_eq _
    have eq : (U.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn U x:=und.card_eq_countP
    rw [full,Graph.degreeIn_append,rows] at large
    rw [eq,add_comm];exact large
  have present : U.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  have charged:=outerCost R tri stock U.toFinset present fresh degrees
  rw [card] at charged
  have innerBound : G.edgeCountIn X≤(13-1)*(13-1)/4+1 := inner tri R (by decide)
  have sumEq : (U.map (G.degreeIn X)).sum=sum R U.toFinset := by
    rw [←List.sum_toFinset _ und]
    exact Finset.sum_congr rfl (fun x _=>rows x)
  have total:=G.edgeCountIn_perm part
  rw [G.edgeCountIn_append,sumEq] at total
  have cycle:=R.good
  have outside:=proper U und (by omega)
  rw [show U.length=L.length-13 by omega] at outside
  omega

#print axioms bound
end Erdos556External.C15Rim13
