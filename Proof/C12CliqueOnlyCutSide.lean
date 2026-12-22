module
import all C12CliqueCutSupport
import all C12CompleteTriangleChain
import all C12TwoEarFit
import all C12SixCliqueAnchors

/-! Christian Hissibini, private. A cut side may contain clique
vertices, so insertion alone does not rule out a side made up only
of those vertices. Its true attachment budget gives a separate proof. -/
namespace Erdos556External.C12CliqueOnlyCutSide

open RamseyC12 SimpleGraph C12ExteriorGeodesic C12CliqueEar C12CliqueExteriorPaths C12CliqueCutPacking
open scoped BigOperators
set_option autoImplicit false

private def tip {n r : Nat} {G : Graph n} {f : Fin r→Fin n} {z : Fin n} (outsideZ : z∈outside f)
    {a b : Fin r} (different : a≠b) (za : G.adj z (f a)=true) (zb : G.adj z (f b)=true) :
    Ear G f 1 (by decide) where
  start := a
  finish := b
  different := different
  interior := fun _=>z
  distinct := fun _ _ _=>Subsingleton.elim _ _
  outside := fun _=>outside_spec.mp outsideZ
  enters := (G.symm _ _).trans za
  steps := fun i j next=>False.elim (by have := i.isLt;have := j.isLt;omega)
  leaves := zb

private theorem common_triangle : ∀ a b c d : Fin 3,a≠b → c≠d →
    a=c ∨ a=d ∨ b=c ∨ b=d := by decide +kernel

theorem excludes {r k : Nat} (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G) {f : Fin r→Fin n.val}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (size : (r=3 ∧ 6≤k ∧ k≤8) ∨ (r=4 ∧ 6≤k ∧ k≤7))
    {kp : 1≤k} (A : Ear G f k kp) (z : Fin n.val)
    (closed : ∀ x∈outside f,x∉Set.range A.interior → x≠z → (attachments G f x).card=0) : False := by
  classical
  let profile := attachments G f
  let I := Set.range A.interior
  let Q := Set.range f
  have route := C12CliqueCutSupport.paid n large G minimal once (size.imp And.left And.left) A z closed
  have row (x : Fin n.val) : (profile x).card≤r := (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
  have base : (∑ i : Fin k,(profile (A.interior i)).card)≤k*r := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>row (A.interior i))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using t
  have active : z∈outside f ∧ z∉I := by
    by_contra missing
    change (if r=3 then 25 else 31)≤ (∑ i : Fin k,(profile (A.interior i)).card)+
      (if z∈outside f ∧ z∉I then (profile z).card else 0) at route
    rw [ite_eq_right missing,Nat.add_zero] at route
    rcases size with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩
    · simp only [ite_true] at route
      omega
    simp only [show ¬(4 : Nat)=3 from by decide, ite_false] at route
    omega
  change (if r=3 then 25 else 31)≤ (∑ i : Fin k,(profile (A.interior i)).card)+
      (if z∈outside f ∧ z∉I then (profile z).card else 0) at route
  rw [ite_eq_left active] at route
  by_cases three : r=3
  · subst r
    have k8 : k=8 := by
      have lim := row z
      simp only [ite_true] at route
      rcases size with ⟨_,lo,hi⟩ | ⟨wrong,_,_⟩
      · omega
      contradiction
    subst k
    have total : 25≤(∑ i : Fin 8,(profile (A.interior i)).card)+(profile z).card := route
    by_cases barely : (profile z).card≤1
    · have full (i : Fin 8) : profile (A.interior i)=Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Fintype.card_fin]
        by_contra missing
        have deficient : (profile (A.interior i)).card≤2 := by have top := row (A.interior i);omega
        have rest := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>row (A.interior j))
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
          Nat.nsmul_eq_mul] at rest
        have split := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) (fun j=>(profile (A.interior j)).card)
          (Finset.mem_univ i)
        change (∑ j∈Finset.univ.erase i,(profile (A.interior j)).card)+(profile (A.interior i)).card=
          ∑ j : Fin 8,(profile (A.interior j)).card at split
        omega
      exact C12CompleteTriangleChain.excludes n large G minimal avoid f once clique A.interior A.distinct A.outside
        (fun i j=>attached (show j∈profile (A.interior i) by rw [full];exact Finset.mem_univ j)) A.steps
    have higher : 2≤(profile z).card := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(profile z).card by omega)
    obtain ⟨b,hb,ba⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={a}) (t:=profile z) (by simp;omega)
    have ab : a≠b := (show b≠a by simpa only [Finset.mem_singleton] using ba).symm
    let B := tip active.1 ab (attached ha) (attached hb)
    have close (P : Ear G f 8 (by decide)) (E : Ear G f 1 (by decide))
        (off : ∀ i j,P.interior i≠E.interior j)
        (different : ¬(P.start=E.start ∧ P.finish=E.finish ∨ P.start=E.finish ∧ P.finish=E.start)) :
        False :=
      avoid (C12TwoEarFit.cycle G f once clique (by decide) (by decide) P E off different (by decide)
        (Or.inr ⟨by decide,common_triangle _ _ _ _ P.different E.different⟩))
    have fresh (i : Fin 8) (j : Fin 1) : A.interior i≠B.interior j :=
      fun eq=>active.2 ⟨i,eq⟩
    by_cases same : A.start=a ∧ A.finish=b ∨ A.start=b ∧ A.finish=a
    · obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={a,b}) (t:=Finset.univ)
        (by rw [Finset.card_pair ab,Finset.card_univ,Fintype.card_fin];decide)
      have ca : c≠a := fun eq=>hc (by simp [eq])
      have cb : c≠b := fun eq=>hc (by simp [eq])
      have cStart : c≠A.start := fun eq=>same.elim (fun e=>ca (eq.trans e.1)) (fun e=>cb (eq.trans e.1))
      have cEnd : c≠A.finish := fun eq=>same.elim (fun e=>cb (eq.trans e.2)) (fun e=>ca (eq.trans e.2))
      by_cases cz : G.adj z (f c)=true
      · let B' := tip active.1 ca cz (attached ha)
        exact close A B' (fun i j=>fresh i j)
          (fun e=>e.elim (fun e=>cStart e.1.symm) (fun e=>cEnd e.2.symm))
      have within : (physicalGraph G).neighborSet (f c)⊆I∪Q := by
        intro x hx
        by_contra absent
        have offQ : x∈outside f := outside_spec.mpr (fun j eq=>absent (Or.inr ⟨j,eq.symm⟩))
        have offI : x∉I := fun h=>absent (Or.inl h)
        have incoming : G.adj x (f c)=true := (show (physicalGraph G).Adj (f c) x from hx).symm
        by_cases xz : x=z
        · exact cz (xz ▸ incoming)
        have empty := closed x offQ offI xz
        have member : c∈profile x := Finset.mem_filter.mpr ⟨Finset.mem_univ c,incoming⟩
        have enough := Finset.card_pos.mpr ⟨c,member⟩
        change (profile x).card=0 at empty
        omega
      have all (i : Fin 8) : G.adj (f c) (A.interior i)=true := by
        by_contra missing
        let H := physicalGraph G
        have floor := C12DenseCliqueAttachment.min_degree G minimal large (f c)
        have pay := C12SixCliqueAnchors.two_missing floor within (Or.inr (show f c∈Q from ⟨c,rfl⟩))
          (Or.inl (show A.interior i∈I from ⟨i,rfl⟩)) (A.outside i c).symm H.irrefl missing
        have union := Set.ncard_union_le I Q
        have ci : I.ncard=8 := by rw [Set.ncard_range_of_injective A.distinct,Nat.card_eq_fintype_card,Fintype.card_fin]
        have cq : Q.ncard=3 := by rw [Set.ncard_range_of_injective once,Nat.card_eq_fintype_card,Fintype.card_fin]
        change step n.val+1+2≤(I∪Q).ncard at pay
        change (I∪Q).ncard≤I.ncard+Q.ncard at union
        have lower : 9≤step n.val := by unfold step;split_ifs <;> omega
        omega
      let E : Ear G f 8 (by decide) := {A with start:=c,different:=cEnd,enters:=all _}
      exact close E B (fun i j=>fresh i j)
        (fun e=>e.elim (fun e=>ca e.1) (fun e=>cb e.1))
    exact close A B fresh same
  have r4 : r=4 := by rcases size with ⟨bad,_,_⟩|⟨ok,_,_⟩;exact (three bad).elim;exact ok
  subst r
  have k7 : k=7 := by
    have lim := row z
    change 31≤_ at route
    rcases size with ⟨wrong,_,_⟩|⟨_,lo,hi⟩
    · contradiction
    omega
  subst k
  have many : 3≤(profile z).card := by change 31≤_ at route;omega
  obtain ⟨a,ha,hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:={A.start,A.finish}) (t:=profile z) (by rw [Finset.card_pair A.different];omega)
  have apartA : a≠A.start := fun eq=>hnew (by simp [eq])
  have apartB : a≠A.finish := fun eq=>hnew (by simp [eq])
  obtain ⟨b,hb,ba⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={a}) (t:=profile z) (by simp;omega)
  have ab : a≠b := (show b≠a by simpa only [Finset.mem_singleton] using ba).symm
  let B := tip active.1 ab (attached ha) (attached hb)
  exact avoid (C12TwoEarFit.cycle G f once clique (by decide) (by decide) A B
    (fun i j eq=>active.2 ⟨i,eq⟩)
    (fun e=>e.elim (fun e=>apartA e.1.symm) (fun e=>apartB e.2.symm))
    (by decide) (Or.inl (by decide)))

#print axioms excludes

end Erdos556External.C12CliqueOnlyCutSide
