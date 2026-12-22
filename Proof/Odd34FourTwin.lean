module
public meta import Lean.PrivateName
import all Odd34FourTwinRoutes
import all Odd35LocalAccounting
import all Odd39SixDetour

namespace Erdos556External.Odd34FourTwin
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPhysical Odd34FourTwinRoutes
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "fanSumFour%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.EndpointFourFan name.getId))

macro "fanSumSeven%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

private theorem sum_four (f : Fin 4→Nat) : (∑ i,f i)=f 0+f 1+f 2+f 3 := by
  have stock : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 4)∉({1,2,3}:Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4)∉({2,3}:Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton]
  omega

private theorem label_zero {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j} (b c : Exterior P Q apart) :
    labels b c 5=b.val.val := by
  change labels b c (Fin.natAdd 5 (0:Fin 2))=b.val.val
  rw [labels,Fin.append_right]
  rfl

private theorem label_one {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j} (b c : Exterior P Q apart) :
    labels b c 6=c.val.val := by
  change labels b c (Fin.natAdd 5 (1:Fin 2))=c.val.val
  rw [labels,Fin.append_right]
  rfl

set_option maxHeartbeats 3000000 in
theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ) (long : 10≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (b0 : G.Adj (Q.vertex 0) b.val.val) (b4 : G.Adj (Q.vertex 4) b.val.val)
    (c0 : G.Adj (Q.vertex 0) c.val.val) (c4 : G.Adj (Q.vertex 4) c.val.val)
    (bCap : contacts Q b.val.val≤2) (cCap : contacts Q c.val.val≤2)
    (bc : G.Adj b.val.val c.val.val)
    (core : ∀ x y : Fin 5,x≠y → ¬((x=0 ∧ y=4) ∨ (x=4 ∧ y=0)) → G.Adj (Q.vertex x) (Q.vertex y)) :
    False := by
  classical
  let Z := Exterior P Q apart
  let U (x : V) := contacts P x
  let E (t : Fin 2) : Z := extras b c t
  let label := labels b c
  have coreLabel (i : Fin 5) : label (Fin.castAdd 2 i)=Q.vertex i := by
    change labels b c (Fin.castAdd 2 i)=Q.vertex i
    rw [labels,Fin.append_left]
  have q0Label : label 0=Q.vertex 0 := label_first b c
  have q4Label : label 4=Q.vertex 4 := label_last b c
  have bLabel : label 5=b.val.val := label_zero b c
  have cLabel : label 6=c.val.val := label_one b c
  have known (x y : Fin 7) (key : lower x y) : G.Adj (label x) (label y) := by
    rcases key with ⟨a,d,ne,no⟩|⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have xi : Fin.castAdd 2 (⟨x.val,a⟩ : Fin 5)=x := Fin.ext rfl
      have yj : Fin.castAdd 2 (⟨y.val,d⟩ : Fin 5)=y := Fin.ext rfl
      rw [←xi,←yj,coreLabel,coreLabel]
      apply core
      · intro same
        exact ne (xi ▸ yj ▸ congrArg (Fin.castAdd 2) same)
      rintro (⟨left,right⟩|⟨left,right⟩)
      · exact no (.inl ⟨Fin.ext (congrArg (fun k : Fin 5=>k.val) left),Fin.ext (congrArg (fun k : Fin 5=>k.val) right)⟩)
      exact no (.inr ⟨Fin.ext (congrArg (fun k : Fin 5=>k.val) left),Fin.ext (congrArg (fun k : Fin 5=>k.val) right)⟩)
    · simpa only [q0Label,bLabel] using b0
    · simpa only [q0Label,cLabel] using c0
    · simpa only [q4Label,bLabel] using b4
    · simpa only [q4Label,cLabel] using c4
    · simpa only [q0Label,bLabel] using b0.symm
    · simpa only [q0Label,cLabel] using c0.symm
    · simpa only [q4Label,bLabel] using b4.symm
    · simpa only [q4Label,cLabel] using c4.symm
    · rwa [bLabel,cLabel]
    rw [cLabel,bLabel]
    exact bc.symm
  have outsideExact (w : Z) (first : G.Adj (Q.vertex 0) w.val.val)
      (last : G.Adj (Q.vertex 4) w.val.val) (cap : contacts Q w.val.val≤2) :
      ∀ i : Fin 5, i≠0 → i≠4 → ¬G.Adj (Q.vertex i) w.val.val := by
    intro i ne0 ne4 hits
    let S := (Finset.univ : Finset (Fin 5)).filter (fun j=>G.Adj w.val.val (Q.vertex j))
    have sub : ({0,4,i}:Finset (Fin 5))⊆S := by
      intro j mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases mem with rfl|rfl|rfl
      · exact first.symm
      · exact last.symm
      exact hits.symm
    have lower := Finset.card_le_card sub
    have deg : S.card=contacts Q w.val.val := (Fintype.card_subtype _).symm
    have three : ({0,4,i} : Finset (Fin 5)).card=3 := by simp [ne0.symm,ne4.symm]
    omega
  have noB := outsideExact b b0 b4 bCap
  have noC := outsideExact c c0 c4 cCap
  have paid (x y : Outside P) (neq : x≠y)
      (hitX : G.Adj (Q.vertex 0) x.val) (hitY : G.Adj (Q.vertex 0) y.val) :
      2*(U x.val+U y.val)≤p+5 := by
    by_contra! plenty
    exact standard (CommonNeighborExtension.extend_through_common
      (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) P x.val y.val (Q.vertex 0)
      (fun eq=>neq (Subtype.ext eq)) x.property y.property (fun i=>apart i 0)
      hitX.symm hitY (by change p+6≤2*(U x.val+U y.val);omega))
  let code (t : Fin 2) (i : Fin 4) : Fin 7 :=
    ([1,2,3,if t=0 then 5 else 6] : List (Fin 7))[i.val]?.getD 0
  let row (t : Fin 2) (i : Fin 4) : Outside P := ⟨label (code t i),fun j=>away b c j _⟩
  have codeInj (t : Fin 2) : Function.Injective (code t) := by fin_cases t <;> decide +kernel
  have rowInj (t : Fin 2) : Function.Injective (row t) :=
    fun _ _ eq=>codeInj t (labels_inj b c different (congrArg Subtype.val eq))
  have edgeZero (t : Fin 2) (i : Fin 4) : G.Adj (Q.vertex 0) (row t i).val := by
    fin_cases t <;> fin_cases i <;>
      first | exact core 0 1 (by decide) (by decide) | exact core 0 2 (by decide) (by decide) |
        exact core 0 3 (by decide) (by decide) | exact b0 | exact c0
  have rowLast (t : Fin 2) : (row t 3).val=(E t).val.val := by
    fin_cases t
    · exact bLabel
    exact cLabel
  have visits (t : Fin 2) (i : Fin 4) (notLast : i≠3) : interior (code t i) := by
    fin_cases t <;> fin_cases i <;> first | exact (notLast rfl).elim | decide
  have pairBudget (t : Fin 2) (i j : Fin 4) (ne : i≠j) :
      2*(U (row t i).val+U (row t j).val)≤p+5 :=
    paid (row t i) (row t j) (fun eq=>ne (rowInj t eq)) (edgeZero t i) (edgeZero t j)
  have group (t : Fin 2) :
      (∑ i, U (row t i).val)=p+5 ∧ degree G.Adj (E t).val.val=δ ∧
      ∀ z : Z,z≠E t → ∃ i : Fin 4,G.Adj (row t i).val z.val.val := by
    let line (i : Fin 4) (z : Z) := G.Adj (row t i).val z.val.val
    have missed (i : Fin 4) : ¬line i (E t) := by
      fin_cases t <;> fin_cases i <;>
        first | exact noB 1 (by decide) (by decide) | exact noB 2 (by decide) (by decide) |
          exact noB 3 (by decide) (by decide) | exact noC 1 (by decide) (by decide) |
          exact noC 2 (by decide) (by decide) | exact noC 3 (by decide) (by decide) |
          exact fun edge=>G.irrefl edge
    have onlyOne (i j : Fin 4) (ne : i≠j) (z : Z) (li : line i z) (lj : line j z) : False := by
      by_cases zb : z=b
      · have atMost (k : Fin 4) (edge : line k b) : k=3 := by
          fin_cases k
          · exact (noB 1 (by decide) (by decide) edge).elim
          · exact (noB 2 (by decide) (by decide) edge).elim
          · exact (noB 3 (by decide) (by decide) edge).elim
          rfl
        exact ne ((atMost i (zb ▸ li)).trans (atMost j (zb ▸ lj)).symm)
      by_cases zc : z=c
      · have atMost (k : Fin 4) (edge : line k c) : k=3 := by
          fin_cases k
          · exact (noC 1 (by decide) (by decide) edge).elim
          · exact (noC 2 (by decide) (by decide) edge).elim
          · exact (noC 3 (by decide) (by decide) edge).elim
          rfl
        exact ne ((atMost i (zc ▸ li)).trans (atMost j (zc ▸ lj)).symm)
      have active : interior (code t i) ∨ interior (code t j) := by
        by_cases hi : i=3
        · exact .inr (visits t j (fun eq=>ne (hi.trans eq.symm)))
        exact .inl (visits t i hi)
      exact detour (close G P Q apart b c different known z zb zc _ _ (fun eq=>ne (codeInj t eq)) active li lj)
    let hits (z : Z) := ((Finset.univ : Finset (Fin 4)).filter (fun i=>line i z)).card
    have hitsSmall (z : Z) : hits z≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact onlyOne i j ne z (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have empty (z : Z) (abs : ∀ i,¬line i z) : hits z=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i mem
      exact abs i (Finset.mem_filter.mp mem).2
    have rearrange :
        (∑ i : Fin 4,Fintype.card {z : Z // line i z})=∑ z,hits z := by
      simp only [hits,Fintype.card_subtype,Finset.card_filter]
      exact Finset.sum_comm
    have subsetCharge (S : Finset Z) (outside : ∀ z∉S,hits z=0) :
        (∑ z,hits z)≤S.card := by
      calc
        (∑ z,hits z)=(∑ z∈S,hits z) :=
          (Finset.sum_subset (Finset.subset_univ _) (fun z _ hz=>outside z hz)).symm
        _≤∑ _∈S,1 := Finset.sum_le_sum (fun z _=>hitsSmall z)
        _=S.card := by simp
    have ambient := split_order G P Q apart
    change Fintype.card V=p+6+Fintype.card Z at ambient
    have exterior : (∑ i : Fin 4,Fintype.card {z : Z // line i z})+1≤Fintype.card Z := by
      rw [rearrange]
      have counted := subsetCharge ((Finset.univ : Finset Z).erase (E t)) (by
        intro z mem
        have same : z=E t := by simpa using mem
        subst z
        exact empty _ missed)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at counted
      have positive := Fintype.card_pos_iff.mpr ⟨E t⟩
      omega
    have pBound : (∑ i,U (row t i).val)≤p+5 := by
      have first := pairBudget t 0 1 (by decide)
      have last := pairBudget t 2 3 (by decide)
      rw [sum_four]
      omega
    have qBound : (∑ i:Fin 4,contacts Q (row t i).val)≤14 := by
      have vertex (j : Fin 5) := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
      have q1 := vertex 1
      have q2 := vertex 2
      have q3 := vertex 3
      rw [sum_four]
      change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3)+
        contacts Q (row t 3).val≤14
      rw [rowLast]
      fin_cases t
      · exact (by change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3)+contacts Q b.val.val≤14;omega)
      exact (by change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3)+contacts Q c.val.val≤14;omega)
    have split (i : Fin 4) : degree G.Adj (row t i).val =
        U (row t i).val+contacts Q (row t i).val+Fintype.card {z : Z // line i z} := by
      have facts := ShortWindowDetours.two_path_degree_split G P Q apart (row t i)
      rw [exterior_rows G P Q apart (fun _=>row t i) 0] at facts
      exact facts
    have allDegrees := congrArg (fun f : Fin 4→Nat => ∑ i,f i) (funext split)
    simp only [Finset.sum_add_distrib] at allDegrees
    have δ0 := minimum (row t 0).val
    have δ1 := minimum (row t 1).val
    have δ2 := minimum (row t 2).val
    have δ3 := minimum (row t 3).val
    have degreeLower : 4*δ≤∑ i : Fin 4,degree G.Adj (row t i).val := by rw [sum_four];omega
    refine ⟨by omega,?_,?_⟩
    · rw [←rowLast]
      rw [sum_four] at allDegrees
      omega
    intro z zNot
    by_contra! missedZ
    have cut := subsetCharge (((Finset.univ : Finset Z).erase (E t)).erase z) (by
      intro w missing
      have only : w=z ∨ w=E t := by
        by_cases same : w=z
        · exact .inl same
        exact .inr (by simpa [Finset.mem_erase] using
          (fun present=>missing (Finset.mem_erase.mpr ⟨same,present⟩) :
            w∉(Finset.univ : Finset Z).erase (E t)))
      rcases only with rfl|rfl
      · exact empty _ missedZ
      exact empty _ missed)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨zNot,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,←rearrange] at cut
    have positive : 2≤Fintype.card Z := by
      have inj : Function.Injective E := extras_inj b c different
      simpa using Fintype.card_le_of_injective E inj
    omega
  obtain ⟨priceB,degreeB,coverB⟩ := group 0
  obtain ⟨priceC,_,_⟩ := group 1
  rw [sum_four,rowLast] at priceB priceC
  change U (Q.vertex 1)+U (Q.vertex 2)+U (Q.vertex 3)+U b.val.val=p+5 at priceB
  change U (Q.vertex 1)+U (Q.vertex 2)+U (Q.vertex 3)+U c.val.val=p+5 at priceC
  have p01 := pairBudget 0 0 1 (by decide)
  have p02 := pairBudget 0 0 2 (by decide)
  have p03 := pairBudget 0 0 3 (by decide)
  have p12 := pairBudget 0 1 2 (by decide)
  have p13 := pairBudget 0 1 3 (by decide)
  have p23 := pairBudget 0 2 3 (by decide)
  change 2*(U (Q.vertex 1)+U (Q.vertex 2))≤p+5 at p01
  change 2*(U (Q.vertex 1)+U (Q.vertex 3))≤p+5 at p02
  change 2*(U (Q.vertex 1)+U b.val.val)≤p+5 at p03
  change 2*(U (Q.vertex 2)+U (Q.vertex 3))≤p+5 at p12
  change 2*(U (Q.vertex 2)+U b.val.val)≤p+5 at p13
  change 2*(U (Q.vertex 3)+U b.val.val)≤p+5 at p23
  let u := U (Q.vertex 1)
  have same2 : U (Q.vertex 2)=u := by dsimp [u]; omega
  have same3 : U (Q.vertex 3)=u := by dsimp [u]; omega
  have sameB : U b.val.val=u := by dsimp [u]; omega
  have sameC : U c.val.val=u := by dsimp [u]; omega
  have pPaid : p+5=4*u := by dsimp [u]; omega
  let NB := (Finset.univ : Finset Z).filter (fun z=>G.Adj b.val.val z.val.val)
  have bNot : b∉NB := by simpa [NB] using G.irrefl (a:=b.val.val)
  have qB : 2≤contacts Q b.val.val := by
    let S := (Finset.univ : Finset (Fin 5)).filter (fun j=>G.Adj b.val.val (Q.vertex j))
    have sub : ({0,4}:Finset (Fin 5))⊆S := by
      intro k mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b0.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b4.symm⟩
    have low := Finset.card_le_card sub
    have shape : S.card=contacts Q b.val.val := (Fintype.card_subtype _).symm
    change 2≤S.card at low
    omega
  have bSplit := ShortWindowDetours.two_path_degree_split G P Q apart b.val
  rw [exterior_rows G P Q apart (fun _=>b.val) 0] at bSplit
  change degree G.Adj b.val.val=U b.val.val+contacts Q b.val.val+Fintype.card {z : Z // G.Adj b.val.val z.val.val} at bSplit
  have bOut : Fintype.card {z : Z // G.Adj b.val.val z.val.val}=NB.card := Fintype.card_subtype _
  change degree G.Adj b.val.val=δ at degreeB
  rw [bOut,degreeB,sameB] at bSplit
  have tip (x : Fin 5) (extreme : x=0 ∨ x=4) : u≤U (Q.vertex x)+3 := by
    let S := (Finset.univ : Finset Z).filter (fun z=>G.Adj (Q.vertex x) z.val.val)
    have sub : S⊆insert b NB := by
      intro z mem
      by_cases isB : z=b
      · exact Finset.mem_insert.mpr (.inl isB)
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_cases isC : z=c
      · exact isC.symm ▸ bc
      obtain ⟨k,hit⟩ := coverB z isB
      by_cases w : k=3
      · subst k
        exact hit
      have qTip := (Finset.mem_filter.mp mem).2
      have active := visits 0 k w
      have diff : Fin.castAdd 2 x≠code 0 k := by
        intro hit
        have eq := congrArg Fin.val hit
        change x.val=(code 0 k).val at eq
        rcases extreme with rfl|rfl <;> unfold interior at active <;> omega
      exact (detour (close G P Q apart b c different known z isB isC (Fin.castAdd 2 x) (code 0 k) diff
        (.inr active) (by change G.Adj (label (Fin.castAdd 2 x)) z.val.val; rwa [coreLabel]) hit)).elim
    have outer := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem bNot] at outer
    let w : Outside P := ⟨Q.vertex x,fun i=>apart i x⟩
    have low := minimum w.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart w,exterior_rows G P Q apart (fun _=>w) 0] at low
    have eq : Fintype.card {z : Z // G.Adj (Q.vertex x) z.val.val}=S.card := Fintype.card_subtype _
    change δ≤U (Q.vertex x)+contacts Q (Q.vertex x)+Fintype.card {z : Z // G.Adj (Q.vertex x) z.val.val} at low
    rw [eq] at low
    have qCap := contacts_at_vertex_bound (fun _ h=>G.irrefl h) Q x
    omega
  have p0 := tip 0 (.inl rfl)
  have p4 := tip 4 (.inr rfl)
  let f (k : Fin 7) : Fin 7 := ([5,6,0,1,2,3,4] : List (Fin 7))[k.val]?.getD 0
  have fInj : Function.Injective f := by decide +kernel
  have steps (k : Fin 6) : G.Adj (label (f k.castSucc)) (label (f k.succ)) := by
    fin_cases k
    · exact bc
    · exact c0.symm
    · exact Q.step 0
    · exact Q.step 1
    · exact Q.step 2
    exact Q.step 3
  let carrier : Path G.Adj 7 := ⟨label∘f,(labels_inj b c different).comp fInj,steps⟩
  have disjoint (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠carrier.vertex j := away b c i (f j)
  have sum := contacts_total G P carrier disjoint standard
  rw [(fanSumSeven% Erdos556External.Odd39SixDetour.sum_seven)] at sum
  change U b.val.val+U c.val.val+U (Q.vertex 0)+U (Q.vertex 1)+U (Q.vertex 2)+
    U (Q.vertex 3)+U (Q.vertex 4)≤p+7 at sum
  rw [sameB,sameC,same2,same3] at sum
  change u+u+U (Q.vertex 0)+u+u+u+U (Q.vertex 4)≤p+7 at sum
  omega

#print axioms exclude
end Erdos556External.Odd34FourTwin
