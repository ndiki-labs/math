module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.OddPathEleven14
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u

macro "odd73Path11FromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem reinsert_crossing {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 12)
    {x y : V} (different : x≠y) (freshX : ∀ k,P.vertex k≠x) (freshY : ∀ k,P.vertex k≠y)
    (first : G.Adj (P.vertex 0) x) (crossX : G.Adj x (P.vertex 2))
    (crossY : G.Adj (P.vertex 1) y) (last : G.Adj y (P.vertex 3)) : Extends P := by
  let P' : Path G.Adj 12 :=
    { vertex := fun i=>if i=1 then x else P.vertex i
      injective := by
        intro i j equal
        simp only at equal
        split at equal <;> split at equal <;> rename_i hi hj
        · exact hi.trans hj.symm
        · exact False.elim (freshX j equal.symm)
        · exact False.elim (freshX i equal)
        exact P.injective equal
      step := by
        intro i
        change G.Adj (if i.castSucc=1 then x else P.vertex i.castSucc)
          (if i.succ=1 then x else P.vertex i.succ)
        by_cases a : i=0
        · subst i
          simpa using first
        by_cases b : i=1
        · subst i
          simpa using crossX
        have left : i.castSucc≠(1 : Fin 12) := by
          intro eq
          have values := congrArg (fun t : Fin 12=>t.val) eq
          change i.val=1 at values
          exact b (Fin.ext values)
        have right : i.succ≠(1 : Fin 12) := by
          intro eq
          have values := congrArg Fin.val eq
          change i.val+1=1 at values
          apply a
          apply Fin.ext
          change i.val=0
          omega
        rw [ite_eq_right left,ite_eq_right right]
        have leftIndex : i.castSucc=(⟨i.val,by have h:=i.isLt;omega⟩ : Fin 12) := Fin.ext rfl
        have rightIndex : i.succ=(⟨i.val+1,by have h:=i.isLt;omega⟩ : Fin 12) := Fin.ext rfl
        rw [leftIndex,rightIndex]
        exact P.step i }
  have originalEnds : P'.vertex 0=P.vertex 0 ∧ P'.vertex 11=P.vertex 11 := by
    constructor <;> rfl
  have left : P'.vertex 2=P.vertex 2 := rfl
  have right : P'.vertex 3=P.vertex 3 := rfl
  have outsideOld (k : Fin 12) : P'.vertex k≠P.vertex 1 := by
    change (if k=1 then x else P.vertex k)≠P.vertex 1
    split <;> rename_i atOne
    · exact (freshX 1).symm
    exact fun eq=>atOne (P.injective eq)
  have outsideY (k : Fin 12) : P'.vertex k≠y := by
    change (if k=1 then x else P.vertex k)≠y
    split
    · exact different
    exact freshY k
  have disjoint (i j : Fin 12) (ne : i≠j) : P.vertex i≠P.vertex j := fun eq=>ne (P.injective eq)
  have growth : Extends P' := by
    refine (odd73Path11FromList%) P' 2 3 [P.vertex 2,P.vertex 1,y,P.vertex 3]
      (by decide) (by change 3<2+3;decide) (by change 2+3≤3+2;decide) ?_ rfl (by rw [left];rfl) (by rw [right];rfl) ?_
    · refine ⟨?_,.cons (P.step 1).symm (.cons crossY (.cons last (.single _)))⟩
      simp [List.nodup_cons,freshY,fun k=>(freshY k).symm,disjoint,
        show (2 : Fin 12)≠1 by decide, show (2 : Fin 12)≠3 by decide,
        show (1 : Fin 12)≠3 by decide]
    · intro v mem firstNe lastNe k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact False.elim (firstNe left.symm)
      · exact outsideOld k
      · exact outsideY k
      exact False.elim (lastNe right.symm)
  obtain ⟨d,lo,hi,R,enter,leave⟩ := growth
  exact ⟨d,lo,hi,R,enter.trans originalEnds.1,leave.trans originalEnds.2⟩

private theorem four_degree_cover {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 12) (absent : ¬Extends P) {x y : V}
    (different : x≠y) (freshX : ∀ k,P.vertex k≠x) (freshY : ∀ k,P.vertex k≠y)
    (first : G.Adj (P.vertex 0) x) (last : G.Adj y (P.vertex 3))
    (dense : Fintype.card V+14≤degree G.Adj x+degree G.Adj (P.vertex 1)+
      degree G.Adj (P.vertex 2)+degree G.Adj y)
    (z : Outside P) : ∃ r : Fin 4,G.Adj (beacon P 0 (by decide) x y r) z.val := by
  classical
  by_contra! noBeacon
  have countX : contacts P x+contacts P (P.vertex 1)≤13 := by
    by_contra! more
    exact absent (insert_one (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by decide) x freshX first (by change 14≤contacts P x+contacts P (P.vertex 1);omega))
  have countY : contacts P y+contacts P (P.vertex 2)≤13 := by
    by_contra! more
    exact absent (insert_one_right (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 2 (by decide) y freshY last.symm (by change 14≤contacts P y+contacts P (P.vertex 2);omega))
  let A := Σ r : Fin 4,{w : Outside P // G.Adj (beacon P 0 (by decide) x y r) w.val}
  let send : A ⊕ Unit → Outside P := Sum.elim (fun a=>a.2.val) (fun _=>z)
  have once : Function.Injective send := by
    rintro (⟨r,a⟩|⟨⟩) (⟨s,b⟩|⟨⟩) same
    · have vertices : a.val=b.val := same
      have equal : r=s := by
        by_contra ne
        have differentIndices : r.val≠s.val := fun v=>ne (Fin.ext v)
        by_cases increasing : r.val<s.val
        · exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
            P 0 (by decide) x y different freshX freshY first last r s increasing
            a.val.val a.val.property a.property (vertices ▸ b.property))
        exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
          P 0 (by decide) x y different freshX freshY first last s r (by omega)
          b.val.val b.val.property b.property (vertices.symm ▸ a.property))
      subst s
      have eq : a=b := Subtype.ext vertices
      subst b
      rfl
    · have same' : a.val=z := same
      exact False.elim (noBeacon r (same' ▸ a.property))
    · have same' : b.val=z := same.symm
      exact False.elim (noBeacon s (same' ▸ b.property))
    rfl
  have stock := Fintype.card_le_of_injective send once
  have members (r : Fin 4) :
      Fintype.card {w : Outside P // G.Adj (beacon P 0 (by decide) x y r) w.val} =
        outsideContacts P (beacon P 0 (by decide) x y r) := rfl
  have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp only [Fintype.card_sum,Fintype.card_unit,A,Fintype.card_sigma,members] at stock
  simp [four,beacon] at stock
  have dx:=degree_split P x
  have d1:=degree_split P (P.vertex 1)
  have d2:=degree_split P (P.vertex 2)
  have dy:=degree_split P y
  have physical := card_outside P
  omega

theorem extend {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 16≤δ) (dense : Fintype.card V+14≤4*δ)
    (P : Path G.Adj 12) : Extends P := by
  classical
  by_contra absent
  have linked {x y : V} (different : x≠y) (freshX : ∀ k,P.vertex k≠x)
      (freshY : ∀ k,P.vertex k≠y) (first : G.Adj (P.vertex 0) x)
      (last : G.Adj y (P.vertex 3)) : G.Adj x y := by
    by_contra noEdge
    have inputs : Fintype.card V+14≤degree G.Adj x+degree G.Adj (P.vertex 1)+
        degree G.Adj (P.vertex 2)+degree G.Adj y := by
      have a:=minimum x
      have b:=minimum (P.vertex 1)
      have c:=minimum (P.vertex 2)
      have d:=minimum y
      omega
    have crossX : G.Adj x (P.vertex 2) := by
      obtain ⟨r,hr⟩ := four_degree_cover G P absent different freshX freshY first last inputs ⟨x,freshX⟩
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact False.elim (G.irrefl hr)
      · exact False.elim (absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
          P x freshX 0 1 rfl first.symm hr.symm))
      · exact hr.symm
      exact False.elim (noEdge hr.symm)
    have crossY : G.Adj (P.vertex 1) y := by
      obtain ⟨r,hr⟩ := four_degree_cover G P absent different freshX freshY first last inputs ⟨y,freshY⟩
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact False.elim (noEdge hr)
      · exact hr
      · exact False.elim (absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
          P y freshY 2 3 rfl hr.symm last))
      exact False.elim (G.irrefl hr)
    exact absent (reinsert_crossing G P different freshX freshY first crossX crossY last)
  have choose (v : V) (used : Finset V) (room : used.card≤3) :
      ∃ x : Outside P,G.Adj v x.val ∧ x.val∉used := by
    by_contra! noFresh
    let A := {x : Outside P // G.Adj v x.val}
    let send (x : A) : ↥used := ⟨x.val.val,noFresh x.val x.property⟩
    have inj : Function.Injective send := by
      intro a b same
      exact Subtype.ext (Subtype.ext (congrArg (fun w : ↥used=>w.val) same))
    have bound:=Fintype.card_le_of_injective send inj
    have enough:=minimum v
    have split := degree_split P v
    have cp := contacts_bound P v
    change Fintype.card A≤Fintype.card ↥used at bound
    rw [Fintype.card_coe] at bound
    change outsideContacts P v≤used.card at bound
    omega
  obtain ⟨x₁,first,_⟩ := choose (P.vertex 0) ∅ (by simp)
  obtain ⟨y₁,a,avoidY₁⟩ := choose (P.vertex 3) {x₁.val} (by simp)
  obtain ⟨x₂,b,avoidX₂⟩ := choose (P.vertex 0) {x₁.val,y₁.val} (Finset.card_insert_le _ _ |>.trans (by simp))
  obtain ⟨y₂,last,avoidY₂⟩ := choose (P.vertex 3) {x₁.val,y₁.val,x₂.val}
    (Finset.card_insert_le _ _ |>.trans (by
      have h:=Finset.card_insert_le y₁.val {x₂.val}
      simp only [Finset.card_singleton] at h
      omega))
  have nyx : y₁.val≠x₁.val := by simpa using avoidY₁
  have nx₂x : x₂.val≠x₁.val := fun eq=>avoidX₂ (by simp [eq])
  have nx₂y : x₂.val≠y₁.val := fun eq=>avoidX₂ (by simp [eq])
  have ny₂x : y₂.val≠x₁.val := fun eq=>avoidY₂ (by simp [eq])
  have ny₂y : y₂.val≠y₁.val := fun eq=>avoidY₂ (by simp [eq])
  have ny₂x₂ : y₂.val≠x₂.val := fun eq=>avoidY₂ (by simp [eq])
  have firstLink:=linked nyx.symm x₁.property y₁.property first a.symm
  have secondLink:=linked nx₂y x₂.property y₁.property b a.symm
  have thirdLink:=linked ny₂x₂.symm x₂.property y₂.property b last.symm
  apply absent
  refine (odd73Path11FromList%) P 0 3 [P.vertex 0,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex 3]
    (by decide) (by change 3<0+5;decide) (by change 0+5≤3+2;decide) ?_ rfl rfl rfl ?_
  · refine ⟨?_,.cons first (.cons firstLink
        (.cons secondLink.symm (.cons thirdLink (.cons last.symm (.single _)))))⟩
    have endpoints : P.vertex 0≠P.vertex 3 :=
      fun eq=>(by decide : (0 : Fin 12)≠3) (P.injective eq)
    simp [List.nodup_cons,x₁.property,x₂.property,y₁.property,y₂.property,
      fun k=>(x₁.property k).symm,fun k=>(x₂.property k).symm,
      fun k=>(y₁.property k).symm,fun k=>(y₂.property k).symm,
      nyx.symm,nx₂x.symm,nx₂y.symm,ny₂x.symm,ny₂y.symm,ny₂x₂.symm,endpoints]
  · intro v member notStart notFinish k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (notStart rfl)
    · exact x₁.property k
    · exact y₁.property k
    · exact x₂.property k
    · exact y₂.property k
    exact False.elim (notFinish rfl)

#print axioms extend
end Erdos556External.OddPathEleven14
