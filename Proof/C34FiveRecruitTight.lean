module
import all C34FiveHot
import all Even20FiveHot
import all Even18FiveHot
import all CroppedUnorderedGapBudget
import all Even20FiveDetourStock
import all Odd35LocalAccounting

namespace Erdos556External.C34FiveRecruitTight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open scoped Classical BigOperators
set_option autoImplicit false
universe u v

private def rows : Fin 8 → Fin 6 := fun i => ([0,1,2,2,3,3,4,5] : List (Fin 6))[i.val]?.getD 0

private def charged : Fin 4 → Fin 6 × Fin 6 :=
  fun i => ([(0,2),(0,3),(2,5),(3,5)] : List (Fin 6 × Fin 6))[i.val]?.getD (0,0)

private def middle : Fin 4 → Fin 6 := fun i => ([1,2,3,4] : List (Fin 6))[i.val]?.getD 0

private theorem charged_order (i : Fin 4) : (charged i).1<(charged i).2 ∧
    (charged i).2.val≤(charged i).1.val+3 := by fin_cases i <;> decide

private theorem column_check : ∀ hit : Fin 6→Bool,
    (∀ i j : Fin 4,i<j → ¬(hit (middle i)=true ∧ hit (middle j)=true)) →
    ¬(hit 0=true ∧ hit 1=true) → ¬(hit 4=true ∧ hit 5=true) →
    Fintype.card {i : Fin 8 // hit (rows i)=true}≤
      2+Fintype.card {j : Fin 4 // hit (charged j).1=true ∧ hit (charged j).2=true} := by decide +kernel

private theorem transpose_count {A : Type u} {Z : Type v} [Fintype A] [Fintype Z] (test : A→Z→Prop)
    [∀ a z,Decidable (test a z)] :
    (∑ a : A,Fintype.card {z : Z // test a z})=∑ z : Z,Fintype.card {a : A // test a z} := by
  rw [←Fintype.card_sigma,←Fintype.card_sigma]
  apply Fintype.card_congr
  exact ⟨fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,
    fun _=>rfl,fun _=>rfl⟩

private def rim (a b : Fin 6) : Prop :=
  a.val+1=b.val ∨ b.val+1=a.val ∨ (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=3 ∧ b=5) ∨ (a=5 ∧ b=3)

private instance (a b : Fin 6) : Decidable (rim a b) := by unfold rim; infer_instance

private def withExtra (i j : Fin 4) : Option (Fin 6)→Option (Fin 6)→Prop
  | some a,some b => rim a b
  | none,some a | some a,none => a=middle i ∨ a=middle j
  | none,none => False

private instance (i j : Fin 4) (a b : Option (Fin 6)) : Decidable (withExtra i j a b) := by
  cases a <;> cases b <;> unfold withExtra <;> infer_instance

private def middleRoute (i j : Fin 4) : List (Option (Fin 6)) :=
  match i.val,j.val with
  | 0,1 => [some 0,some 1,none,some 2,some 3,some 4,some 5]
  | 0,2 => [some 0,some 2,some 1,none,some 3,some 4,some 5]
  | 0,3 => [some 0,some 2,some 1,none,some 4,some 3,some 5]
  | 1,2 => [some 0,some 1,some 2,none,some 3,some 4,some 5]
  | 1,3 => [some 0,some 1,some 2,none,some 4,some 3,some 5]
  | 2,3 => [some 0,some 1,some 2,some 3,none,some 4,some 5]
  | _,_ => []

private theorem certified : ∀ i j : Fin 4,i<j → Detour (q:=5) (some (0:Fin 6)) (some 5)
    (middleRoute i j) (withExtra i j) := by decide +kernel

private theorem maximal_hits {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (long : 2≤p) (even : p%2=0) (standard : ¬Extends P)
    (x : V) (fresh : ∀ i,P.vertex i≠x) (full : 2*contacts P x=p+2) :
    G.Adj x (P.vertex ⟨0,by omega⟩) ∧ G.Adj x (P.vertex ⟨2,by omega⟩) := by
  classical
  let Hit := {i : Fin (p+1) // G.Adj x (P.vertex i)}
  let bucket (i : Hit) : Fin (p/2+1) := ⟨(i.val.val+1)/2,by have h:=i.val.isLt;omega⟩
  have neighbor (i j : Hit) (step : i.val.val+1=j.val.val) : False :=
    standard (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P x fresh
      i.val j.val step i.property j.property)
  have once : Function.Injective bucket := by
    intro i j equal
    have same : (i.val.val+1)/2=(j.val.val+1)/2 := congrArg Fin.val equal
    rcases (show i.val.val=j.val.val ∨ i.val.val+1=j.val.val ∨ j.val.val+1=i.val.val by omega) with h|h|h
    · exact Subtype.ext (Fin.ext h)
    · exact (neighbor i j h).elim
    exact (neighbor j i h).elim
  have room : Fintype.card Hit=Fintype.card (Fin (p/2+1)) := by
    rw [Fintype.card_fin]
    change 2*Fintype.card Hit=p+2 at full
    omega
  have onto : Function.Surjective bucket :=
    ((Fintype.bijective_iff_injective_and_card bucket).mpr ⟨once,room⟩).2
  obtain ⟨a,left⟩ := onto ⟨0,by omega⟩
  obtain ⟨b,right⟩ := onto ⟨1,by omega⟩
  have atFirst : a.val=⟨0,by omega⟩ := Fin.ext (by
    have same : (a.val.val+1)/2=0 := congrArg Fin.val left
    change a.val.val=0
    omega)
  have atThird : b.val=⟨2,by omega⟩ := Fin.ext (by
    have same : (b.val.val+1)/2=1 := congrArg Fin.val right
    have index : a.val.val=0 := congrArg Fin.val atFirst
    change b.val.val=2
    by_contra! notTwo
    exact neighbor a b (by omega))
  exact ⟨atFirst ▸ a.property,atThird ▸ b.property⟩

private theorem shared_centers {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (long : 2≤p)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) :
    contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p+1 := by
  classical
  have a := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 2) (fun i=>apart i 2)
  have b := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 3) (fun i=>apart i 3)
  by_contra! large
  have even : p%2=0 := by omega
  obtain ⟨enter,_⟩ := maximal_hits G P long even standard (Q.vertex 2) (fun i=>apart i 2) (by omega)
  obtain ⟨_,leave⟩ := maximal_hits G P long even standard (Q.vertex 3) (fun i=>apart i 3) (by omega)
  let i : Fin (p+1) := ⟨0,by omega⟩
  let j : Fin (p+1) := ⟨2,by omega⟩
  have ij : P.vertex i≠P.vertex j := fun same=>by
    have values := congrArg Fin.val (P.injective same)
    change 0=2 at values; omega
  have xy : Q.vertex 2≠Q.vertex 3 := fun same=>(by decide : (2:Fin 6)≠3) (Q.injective same)
  let D : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [P.vertex i,Q.vertex 2,Q.vertex 3,P.vertex j]
    ⟨by simp [List.nodup_cons,apart,ij,xy,Ne.symm (apart j 2),Ne.symm (apart j 3)],
      .cons enter.symm (.cons (Q.step 2) (.cons leave (.single _)))⟩ rfl
  apply standard
  apply PathExtension.from_detour P D i j (by simp [i,j]) (by simp [i,j]) (by simp [i,j]) rfl rfl
  intro t positive upper k
  have choices : t.val=1 ∨ t.val=2 := by omega
  rcases choices with h|h
  · simpa [D,Erdos556.IndexedPaths.ofList,h] using apart k 2
  simpa [D,Erdos556.IndexedPaths.ofList,h] using apart k 3

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+5≤4*δ) (long : 14≤p) (slack : 16≤p ∨ Fintype.card V+6≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (tight : Even20FiveDetourStock.Tight (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ i j : Fin 6,i<j → j.val ≤ i.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  let Z := Exterior P Q apart
  let firstPattern : Prop := Odd36FiveDetourMissing.missing G Q={2,3,5,6,7,8,9}
  have coreBudget : (∑ i : Fin 8,contacts Q (Q.vertex (rows i)))≤(if firstPattern then 22 else 20) := by
    have agreement : (∑ i : Fin 8,contacts Q (Q.vertex (rows i)))=
        ∑ i : Fin 8,Odd34FiveGraph.modelDegree (Odd36FiveDetourMissing.missing G Q) (rows i) :=
      Finset.sum_congr rfl (fun _ _=>(Odd34FiveGraph.degree_agrees G Q _).symm)
    rw [agreement]
    rcases tight with first|second
    · simp only [firstPattern,first]
      decide +kernel
    simp only [firstPattern,second]
    decide +kernel
  have chord02 : G.Adj (Q.vertex 0) (Q.vertex 2) := by
    apply (Odd34FiveGraph.graph_agrees G Q _ _).mp
    rcases tight with first|second
    · rw [first]
      decide +kernel
    rw [second]
    decide +kernel
  have chord35 : G.Adj (Q.vertex 3) (Q.vertex 5) := by
    apply (Odd34FiveGraph.graph_agrees G Q _ _).mp
    rcases tight with first|second
    · rw [first]
      decide +kernel
    rw [second]
    decide +kernel
  have rimSound (a b : Fin 6) (actual : rim a b) : G.Adj (Q.vertex a) (Q.vertex b) := by
    rcases actual with step|step|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · let i : Fin 5 := ⟨a.val,by have h:=b.isLt;omega⟩
      have same : i.succ=b := Fin.ext step
      exact same ▸ Q.step i
    · let i : Fin 5 := ⟨b.val,by have h:=a.isLt;omega⟩
      have same : i.succ=a := Fin.ext step
      exact same ▸ (Q.step i).symm
    · exact chord02
    · exact chord02.symm
    · exact chord35
    exact chord35.symm
  let hit (a : Fin 6) (z : Z) : Prop := G.Adj (Q.vertex a) z.val.val
  have middleSep (i j : Fin 4) (ij : i<j) (z : Z) (hi : hit (middle i) z) (hj : hit (middle j) z) : False := by
    let name (x : Option (Fin 6)) : V := x.elim z.val.val Q.vertex
    have once : Function.Injective name := by
      intro a b same
      cases a <;> cases b
      · rfl
      · exact (z.property _ (Subtype.ext same.symm)).elim
      · exact (z.property _ (Subtype.ext same)).elim
      exact congrArg some (Q.injective same)
    have offP (i : Fin (p+1)) (a : Option (Fin 6)) : P.vertex i≠name a := by
      cases a
      · exact z.val.property i
      exact apart i _
    apply detour
    refine Odd35LocalRoute.extend G P Q name once offP (some 0) (some 5) rfl rfl
      (middleRoute i j) (withExtra i j) (certified i j ij) ?_
    intro a b edge
    cases a <;> cases b
    · exact edge.elim
    · rcases edge with rfl|rfl
      · exact hi.symm
      exact hj.symm
    · rcases edge with rfl|rfl
      · exact hi
      exact hj
    exact rimSound _ _ edge
  have consecutive (i j : Fin 6) (step : i.val+1=j.val) (z : Z)
      (hi : hit i z) (hj : hit j z) : False :=
    ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (fun _ _ edge=>edge.symm) (liftOutside P Q apart)
        z.val z.property i j step hi.symm hj.symm)
  let line (i : Fin 8) (z : Z) := hit (rows i) z
  let pay (i : Fin 4) (z : Z) := hit (charged i).1 z ∧ hit (charged i).2 z
  have bound (z : Z) : Fintype.card {i : Fin 8 // line i z}≤2+Fintype.card {i : Fin 4 // pay i z} := by
    let B (a : Fin 6) : Bool := decide (hit a z)
    have none (i j : Fin 4) (ij : i<j) : ¬(B (middle i)=true ∧ B (middle j)=true) := by
      rintro ⟨hi,hj⟩
      exact middleSep i j ij z (of_decide_eq_true hi) (of_decide_eq_true hj)
    have zero : ¬(B 0=true ∧ B 1=true) := by
      rintro ⟨left,right⟩
      exact consecutive 0 1 (by decide) z (of_decide_eq_true left) (of_decide_eq_true right)
    have last : ¬(B 4=true ∧ B 5=true) := by
      rintro ⟨left,right⟩
      exact consecutive 4 5 (by decide) z (of_decide_eq_true left) (of_decide_eq_true right)
    have price := column_check B none zero last
    have eqL : Fintype.card {i : Fin 8 // B (rows i)=true}=Fintype.card {i : Fin 8 // line i z} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun i=>by simp [B,line])
    have eqP : Fintype.card {i : Fin 4 // B (charged i).1=true ∧ B (charged i).2=true}=
        Fintype.card {i : Fin 4 // pay i z} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun i=>by simp [B,pay])
    rwa [eqL,eqP] at price
  have spare (i : Fin 4) : Fintype.card {z : Z // pay i z}≤1 := by
    have unique : Subsingleton {z : Z // pay i z} := ⟨fun x y=>Subtype.ext
      (noRepeat _ _ (charged_order i).1 (charged_order i).2 _ _ x.property.1 x.property.2
        y.property.1 y.property.2)⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr unique
  have totalOutside : (∑ i : Fin 8,Fintype.card {z : Z // line i z})≤2*Fintype.card Z+4 := by
    rw [transpose_count line]
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Z)) (fun z _=>bound z)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
    rw [←transpose_count pay] at sum
    have paySum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun i _=>spare i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one] at paySum
    omega
  have pAll := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ h=>h)
  let U := Q.window (D:=1) ⟨2,by decide⟩
  have pTwo := CroppedUnorderedGapBudget.selected_injective G (q:=1) P U
    (fun i j=>apart i ⟨2+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
  have pair : contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p-3 := by
    have all : (Finset.univ : Finset (Fin 2))={0,1} := by decide
    rw [all,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at pTwo
    change contacts P (Q.vertex 2)+contacts P (Q.vertex 3)+(p+2)/3≤p+2 at pTwo
    omega
  have payment : (∑ i : Fin 6,contacts P (Q.vertex i))≤p+4 := by
    change (∑ i : Fin 6,contacts P (Q.vertex i))+(p+6)/7≤p+6 at pAll
    omega
  have sumIdentity (f : Fin 6→Nat) : (∑ i : Fin 8,f (rows i))=(∑ i : Fin 6,f i)+f 2+f 3 := by
    have eight : (Finset.univ : Finset (Fin 8))={0,1,2,3,4,5,6,7} := by decide +kernel
    have six : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide +kernel
    rw [eight,six]
    simp [rows,Finset.sum_insert,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have pBudget : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p+1 := by
    calc
      _ = (∑ i : Fin 6,contacts P (Q.vertex i))+
          (contacts P (Q.vertex 2)+contacts P (Q.vertex 3)) := by
        rw [←Nat.add_assoc]
        exact sumIdentity (fun i=>contacts P (Q.vertex i))
      _ ≤ (p+4)+(p-3) := Nat.add_le_add payment pair
      _ = 2*p+1 := by omega
  have better (first : firstPattern) : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p-1 := by
    by_cases short : p≤15
    · have same (f : Fin 6 → Nat) : (∑ i : Fin 8,f (rows i)) =
          ∑ i : Fin 8,f (Even20FiveHot.rows i) := by
        have full : (Finset.univ : Finset (Fin 8))={0,1,2,3,4,5,6,7} := by decide
        rw [full]
        simp [rows, Even20FiveHot.rows, Finset.sum_insert, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [same (fun i => contacts P (Q.vertex i))]
      have paid := Even20FiveHot.payment G P Q apart standard short first
      omega
    have all : (∑ i : Fin 6,contacts P (Q.vertex i))≤p+3 := by
      change (∑ i : Fin 6,contacts P (Q.vertex i))+(p+6)/7≤p+6 at pAll
      omega
    have mid : contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p-4 := by
      have full : (Finset.univ : Finset (Fin 2))={0,1} := by decide
      rw [full,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at pTwo
      change contacts P (Q.vertex 2)+contacts P (Q.vertex 3)+(p+2)/3≤p+2 at pTwo
      omega
    rw [sumIdentity (fun i => contacts P (Q.vertex i))]
    omega
  have lateBudget (enough : 16≤p) : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p-1 := by
    change (∑ i : Fin 6,contacts P (Q.vertex i))+(p+6)/7≤p+6 at pAll
    have all : (∑ i : Fin 6,contacts P (Q.vertex i))≤p+3 := by omega
    have mid : contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p-4 := by
      have index : (Finset.univ : Finset (Fin 2))={0,1} := by decide
      rw [index,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at pTwo
      change contacts P (Q.vertex 2)+contacts P (Q.vertex 3)+(p+2)/3≤p+2 at pTwo
      omega
    rw [sumIdentity (fun i=>contacts P (Q.vertex i))]
    omega
  have one (i : Fin 8) : δ≤contacts P (Q.vertex (rows i))+contacts Q (Q.vertex (rows i))+
      Fintype.card {z : Z // line i z} := by
    let x : Outside P := ⟨Q.vertex (rows i),fun j=>apart j _⟩
    have low := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at low
    exact low
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 8))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  have size := split_order G P Q apart
  change Fintype.card V=p+7+Fintype.card Z at size
  by_cases first : firstPattern
  · simp only [first,if_true] at coreBudget
    rcases slack with late|dense
    · have paid : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p-3 := by
        by_cases short : p≤23
        · have same (f : Fin 6 → Nat) : (∑ i : Fin 8,f (rows i)) =
              ∑ i : Fin 8,f (Even18FiveHot.rows i) := by
            have full : (Finset.univ : Finset (Fin 8))={0,1,2,3,4,5,6,7} := by decide
            rw [full]
            simp [rows, Even18FiveHot.rows, Finset.sum_insert, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rw [same (fun i=>contacts P (Q.vertex i))]
          by_cases small : p≤17
          · have localBudget := C34FiveHot.payment G P Q apart standard small first
            omega
          have localBudget := Even18FiveHot.payment G P Q apart standard short first
          omega
        have all : (∑ i : Fin 6,contacts P (Q.vertex i))≤p+2 := by
          change (∑ i : Fin 6,contacts P (Q.vertex i))+(p+6)/7≤p+6 at pAll
          omega
        have mid : contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p-5 := by
          have index : (Finset.univ : Finset (Fin 2))={0,1} := by decide
          rw [index,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at pTwo
          change contacts P (Q.vertex 2)+contacts P (Q.vertex 3)+(p+2)/3≤p+2 at pTwo
          omega
        rw [sumIdentity (fun i=>contacts P (Q.vertex i))]
        omega
      omega
    have paid := better first
    omega
  simp only [first,if_false] at coreBudget
  rcases slack with late|dense
  · have paid := lateBudget late
    omega
  omega

private def extraRoute (i j : Fin 6) : List (Option (Fin 6)) :=
  if i=0 ∧ j=1 then [some 0,none,some 1,some 2,some 3,some 4,some 5]
  else if i=0 ∧ j=2 then [some 0,none,some 2,some 1,some 3,some 4,some 5]
  else if i=0 ∧ j=3 then [some 0,none,some 3,some 1,some 2,some 4,some 5]
  else if i=1 ∧ j=2 then [some 0,some 1,none,some 2,some 3,some 4,some 5]
  else if i=1 ∧ j=3 then [some 0,some 1,none,some 3,some 2,some 4,some 5]
  else if i=2 ∧ j=3 then [some 0,some 1,some 2,none,some 3,some 4,some 5]
  else if i=2 ∧ j=4 then [some 0,some 1,some 3,some 2,none,some 4,some 5]
  else if i=2 ∧ j=5 then [some 0,some 1,some 3,some 4,some 2,none,some 5]
  else if i=3 ∧ j=4 then [some 0,some 1,some 2,some 3,none,some 4,some 5]
  else if i=3 ∧ j=5 then [some 0,some 1,some 2,some 4,some 3,none,some 5]
  else if i=4 ∧ j=5 then [some 0,some 1,some 2,some 3,some 4,none,some 5]
  else []

private def extraEdge (i j : Fin 6) : Prop := Odd34FiveGraph.graph {1,2,3,7,9,10} i j
private instance (i j : Fin 6) : Decidable (extraEdge i j) := by unfold extraEdge;infer_instance
private def extraAdj (i j : Fin 6) : Option (Fin 6)→Option (Fin 6)→Prop
  | some u,some v => extraEdge u v
  | some u,none | none,some u => u=i ∨ u=j
  | none,none => False

private instance (i j : Fin 6) (a b : Option (Fin 6)) : Decidable (extraAdj i j a b) := by
  cases a <;> cases b <;> unfold extraAdj <;> infer_instance

private theorem extraCheck : ∀ i j : Fin 6,extraRoute i j≠[] →
    Detour (q:=5) (some (0:Fin 6)) (some 5) (extraRoute i j) (extraAdj i j) := by decide +kernel

private theorem extraScore : ∀ flag : Fin 6→Bool,
    (∀ i j,extraRoute i j≠[] → ¬(flag i=true ∧ flag j=true)) →
    Fintype.card {i : Fin 8 // flag (rows i)=true}≤2 := by decide +kernel

theorem exclude_extra {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+5≤4*δ) (long : 14≤p) (slack : 16≤p ∨ Fintype.card V+6≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (exactMask : Even20FiveDetourStock.Extra (Odd36FiveDetourMissing.missing G Q)) : False := by
  classical
  let Z := Exterior P Q apart
  unfold Even20FiveDetourStock.Extra at exactMask
  have coreBudget : (∑ i : Fin 8,contacts Q (Q.vertex (rows i)))≤24 := by
    have agreement : (∑ i : Fin 8,contacts Q (Q.vertex (rows i)))=
        ∑ i : Fin 8,Odd34FiveGraph.modelDegree (Odd36FiveDetourMissing.missing G Q) (rows i) :=
      Finset.sum_congr rfl (fun _ _=>(Odd34FiveGraph.degree_agrees G Q _).symm)
    rw [agreement,exactMask]
    decide +kernel
  let hit (a : Fin 6) (z : Z) : Prop := G.Adj (Q.vertex a) z.val.val
  let line (i : Fin 8) (z : Z) := hit (rows i) z
  have noPair (i j : Fin 6) (cert : extraRoute i j≠[]) (z : Z) (hi : hit i z) (hj : hit j z) : False := by
    let name (x : Option (Fin 6)) : V := x.elim z.val.val Q.vertex
    have once : Function.Injective name := by
      intro a b same
      cases a <;> cases b
      · rfl
      · exact (z.property _ (Subtype.ext same.symm)).elim
      · exact (z.property _ (Subtype.ext same)).elim
      exact congrArg some (Q.injective same)
    have offP (i : Fin (p+1)) (a : Option (Fin 6)) : P.vertex i≠name a := by
      cases a
      · exact z.val.property i
      exact apart i _
    apply detour
    refine Odd35LocalRoute.extend G P Q name once offP (some 0) (some 5) rfl rfl
      (extraRoute i j) (extraAdj i j) (extraCheck i j cert) ?_
    intro a b edge
    cases a <;> cases b
    · exact edge.elim
    · rcases edge with rfl|rfl
      · exact hi.symm
      exact hj.symm
    · rcases edge with rfl|rfl
      · exact hi
      exact hj
    apply (Odd34FiveGraph.graph_agrees G Q _ _).mp
    rw [exactMask]
    exact edge
  have bound (z : Z) : Fintype.card {i : Fin 8 // line i z}≤2 := by
    let flag (i : Fin 6) : Bool := decide (hit i z)
    have forbidden (i j : Fin 6) (cert : extraRoute i j≠[]) :
        ¬(flag i=true ∧ flag j=true) := by
      rintro ⟨hi,hj⟩
      exact noPair i j cert z (of_decide_eq_true hi) (of_decide_eq_true hj)
    have pay := extraScore flag forbidden
    have eq : Fintype.card {i : Fin 8 // flag (rows i)=true}=Fintype.card {i : Fin 8 // line i z} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun i=>by simp [flag,line]))
    rwa [eq] at pay
  have totalOutside : (∑ i : Fin 8,Fintype.card {z : Z // line i z})≤2*Fintype.card Z := by
    rw [transpose_count line]
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Z)) (fun z _=>bound z)
    simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
    omega
  have pAll := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ h=>h)
  let U := Q.window (D:=1) ⟨2,by decide⟩
  have pTwo := CroppedUnorderedGapBudget.selected_injective G (q:=1) P U
    (fun i j=>apart i ⟨2+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
  have pair : contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p-3 := by
    have all : (Finset.univ : Finset (Fin 2))={0,1} := by decide
    rw [all,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at pTwo
    change contacts P (Q.vertex 2)+contacts P (Q.vertex 3)+(p+2)/3≤p+2 at pTwo
    omega
  have payment : (∑ i : Fin 6,contacts P (Q.vertex i))≤p+4 := by
    change (∑ i : Fin 6,contacts P (Q.vertex i))+(p+6)/7≤p+6 at pAll
    omega
  have sumIdentity (f : Fin 6→Nat) : (∑ i : Fin 8,f (rows i))=(∑ i : Fin 6,f i)+f 2+f 3 := by
    have eight : (Finset.univ : Finset (Fin 8))={0,1,2,3,4,5,6,7} := by decide +kernel
    have six : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide +kernel
    rw [eight,six]
    simp [rows,Finset.sum_insert,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have pBudget : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p+1 := by
    calc
      _ = (∑ i : Fin 6,contacts P (Q.vertex i))+
          (contacts P (Q.vertex 2)+contacts P (Q.vertex 3)) := by
        rw [←Nat.add_assoc]
        exact sumIdentity (fun i=>contacts P (Q.vertex i))
      _ ≤ (p+4)+(p-3) := Nat.add_le_add payment pair
      _ = 2*p+1 := by omega
  have lateBudget (enough : 16≤p) : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p-1 := by
    change (∑ i : Fin 6,contacts P (Q.vertex i))+(p+6)/7≤p+6 at pAll
    have all : (∑ i : Fin 6,contacts P (Q.vertex i))≤p+3 := by omega
    have mid : contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p-4 := by
      have index : (Finset.univ : Finset (Fin 2))={0,1} := by decide
      rw [index,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at pTwo
      change contacts P (Q.vertex 2)+contacts P (Q.vertex 3)+(p+2)/3≤p+2 at pTwo
      omega
    rw [sumIdentity (fun i=>contacts P (Q.vertex i))]
    omega
  have one (i : Fin 8) : δ≤contacts P (Q.vertex (rows i))+contacts Q (Q.vertex (rows i))+
      Fintype.card {z : Z // line i z} := by
    let x : Outside P := ⟨Q.vertex (rows i),fun j=>apart j _⟩
    have low := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at low
    exact low
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 8))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  have size := split_order G P Q apart
  change Fintype.card V=p+7+Fintype.card Z at size
  rcases slack with late|dense
  · have paid := lateBudget late
    omega
  omega

#print axioms exclude_extra

#print axioms exclude
end Erdos556External.C34FiveRecruitTight
