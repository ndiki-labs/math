module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Even22PathEight10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u

macro "even22PathFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem covers_or_link {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 9) (absent : ¬Extends P) {x y : V}
    (different : x≠y) (freshX : ∀ k,P.vertex k≠x) (freshY : ∀ k,P.vertex k≠y)
    (first : G.Adj (P.vertex 0) x) (last : G.Adj y (P.vertex 3))
    (noEdge : ¬G.Adj x y) (noCrossX : ¬G.Adj x (P.vertex 2))
    (noCrossY : ¬G.Adj y (P.vertex 1))
    (dense : Fintype.card V+10≤degree G.Adj x+degree G.Adj (P.vertex 1)+
      degree G.Adj (P.vertex 2)+degree G.Adj y)
    : False := by
  classical
  have countX : contacts P x+contacts P (P.vertex 1)≤10 := by
    by_contra! more
    exact absent (insert_one (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by decide) x freshX first (by change 11≤contacts P x+contacts P (P.vertex 1);omega))
  have countY : contacts P y+contacts P (P.vertex 2)≤10 := by
    by_contra! more
    exact absent (insert_one_right (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 2 (by decide) y freshY last.symm (by change 11≤contacts P y+contacts P (P.vertex 2);omega))
  let A := Σ r : Fin 4,{w : Outside P // G.Adj (beacon P 0 (by decide) x y r) w.val}
  let X : Outside P := ⟨x,freshX⟩
  let Y : Outside P := ⟨y,freshY⟩
  have missesX (r : Fin 4) : ¬G.Adj (beacon P 0 (by decide) x y r) X.val := by
    fin_cases r
    · exact G.irrefl
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P x freshX 0 1 rfl first.symm e.symm)
    · exact fun e=>noCrossX e.symm
    exact fun e=>noEdge e.symm
  have missesY (r : Fin 4) : ¬G.Adj (beacon P 0 (by decide) x y r) Y.val := by
    fin_cases r
    · exact noEdge
    · exact fun e=>noCrossY e.symm
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P y freshY 2 3 rfl e.symm last)
    exact G.irrefl
  let send : A ⊕ Fin 2 → Outside P := Sum.elim (fun a=>a.2.val) (fun k=>if k=0 then X else Y)
  have once : Function.Injective send := by
    rintro (⟨r,a⟩|k) (⟨s,b⟩|l) same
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
    · fin_cases l
      · exact (missesX r ((show a.val=X from same) ▸ a.property)).elim
      exact (missesY r ((show a.val=Y from same) ▸ a.property)).elim
    · fin_cases k
      · exact (missesX s ((show b.val=X from same.symm) ▸ b.property)).elim
      exact (missesY s ((show b.val=Y from same.symm) ▸ b.property)).elim
    fin_cases k <;> fin_cases l
    · rfl
    · exact (different (congrArg Subtype.val (show X=Y from same))).elim
    · exact (different (congrArg Subtype.val (show X=Y from same.symm))).elim
    rfl
  have stock := Fintype.card_le_of_injective send once
  have members (r : Fin 4) :
      Fintype.card {w : Outside P // G.Adj (beacon P 0 (by decide) x y r) w.val} =
        outsideContacts P (beacon P 0 (by decide) x y r) := rfl
  have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp only [Fintype.card_sum,Fintype.card_fin,A,Fintype.card_sigma,members] at stock
  simp [four,beacon] at stock
  have dx:=degree_split P x
  have d1:=degree_split P (P.vertex 1)
  have d2:=degree_split P (P.vertex 2)
  have dy:=degree_split P y
  have physical := card_outside P
  omega

private theorem fan_cap {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 9) (absent : ¬Extends P) {δ : Nat} (minimum : ∀ v,δ≤degree G.Adj v)
    (stock : 35≤δ) (dense : Fintype.card V+10≤4*δ)
    (i j : Fin 9) (gap : j.val=i.val+2) :
    Fintype.card {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}≤4 := by
  classical
  let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
  let map (a : Σ x : Fan,{z : Outside P // G.Adj x.val.val z.val}) : Outside P := a.2.val
  have once : Function.Injective map := by
    rintro ⟨x,z⟩ ⟨y,w⟩ eq
    have zw : z.val=w.val := eq
    have xy : x=y := by
      by_contra ne
      have dz : x.val.val≠z.val.val := fun eq=>G.irrefl (show G.Adj z.val.val z.val.val by simpa only [eq] using z.property)
      have dw : y.val.val≠z.val.val := by
        intro eq
        have same : y.val.val=w.val.val := eq.trans (congrArg Subtype.val zw)
        exact G.irrefl (show G.Adj w.val.val w.val.val by simpa only [same] using w.property)
      have dy : x.val.val≠y.val.val := fun eq=>ne (Subtype.ext (Subtype.ext eq))
      have sep : P.vertex i≠P.vertex j := fun eq=>by
        have values := congrArg Fin.val (P.injective eq)
        omega
      apply absent
      refine (even22PathFromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
        (by omega) (by change j.val < i.val+4;omega) (by change i.val+4 ≤ j.val+2;omega)
        ?_ rfl rfl rfl ?_
      · refine ⟨?_,.cons x.property.1 (.cons z.property (.cons ?_ (.cons y.property.2.symm (.single _))))⟩
        · simp [List.nodup_cons,sep,dz,dw.symm,dy,x.val.property,y.val.property,z.val.property,
            fun k=>(x.val.property k).symm,fun k=>(y.val.property k).symm,fun k=>(z.val.property k).symm]
        rw [zw]
        exact w.property.symm
      intro v mem firstNe lastNe k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · exact (firstNe rfl).elim
      · exact x.val.property k
      · exact z.val.property k
      · exact y.val.property k
      exact (lastNe rfl).elim
    subst y
    exact congrArg (Sigma.mk x) (Subtype.ext zw)
  have count := Fintype.card_le_of_injective map once
  rw [Fintype.card_sigma] at count
  have per (x : Fan) : δ-10≤Fintype.card {z : Outside P // G.Adj x.val.val z.val} := by
    have total := degree_split P x.val.val
    have inside := contacts_bound P x.val.val
    have lower := minimum x.val.val
    change δ-10≤outsideContacts P x.val.val
    omega
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Fan)) (fun x _=>per x)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
  change Fintype.card Fan≤4
  by_contra! large
  have low : 5*(δ-10)≤Fintype.card Fan*(δ-10) := Nat.mul_le_mul_right _ (by omega)
  have order := card_outside P
  omega

theorem extend_stock35 {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 35≤δ) (dense : Fintype.card V+10≤4*δ)
    (P : Path G.Adj 9) : Extends P := by
  classical
  by_contra absent
  have linked {x y : V} (different : x≠y) (freshX : ∀ k,P.vertex k≠x)
      (freshY : ∀ k,P.vertex k≠y) (first : G.Adj (P.vertex 0) x)
      (last : G.Adj y (P.vertex 3)) (offX : ¬G.Adj x (P.vertex 2))
      (offY : ¬G.Adj y (P.vertex 1)) : G.Adj x y := by
    by_contra noEdge
    have inputs : Fintype.card V+10≤degree G.Adj x+degree G.Adj (P.vertex 1)+
        degree G.Adj (P.vertex 2)+degree G.Adj y := by
      have a:=minimum x
      have b:=minimum (P.vertex 1)
      have c:=minimum (P.vertex 2)
      have d:=minimum y
      omega
    exact covers_or_link G P absent different freshX freshY first last noEdge offX offY inputs
  have choose (i j : Fin 9) (gap : j.val=i.val+2) (left : Bool) (used : Finset V)
      (room : used.card≤3) :
      let v := P.vertex (if left then i else j)
      let u := P.vertex (if left then j else i)
      ∃ x : Outside P,G.Adj v x.val ∧ ¬G.Adj x.val u ∧ x.val∉used := by
    dsimp only
    let v := P.vertex (if left then i else j)
    let u := P.vertex (if left then j else i)
    let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
    let A := {x : Outside P // G.Adj v x.val}
    by_contra! none
    have cap : Fintype.card Fan≤4 := fan_cap G P absent minimum stock dense i j gap
    have hits (a : A) (other : G.Adj a.val.val u) : G.Adj (P.vertex i) a.val.val ∧ G.Adj (P.vertex j) a.val.val := by
      cases left
      · exact ⟨other.symm,a.property⟩
      · exact ⟨a.property,other.symm⟩
    let send (a : A) : Fan ⊕ ↥used :=
      if other : G.Adj a.val.val u then .inl ⟨a.val,hits a other⟩
      else .inr ⟨a.val.val,none a.val a.property other⟩
    have inj : Function.Injective send := by
      intro a b eq
      by_cases ha : G.Adj a.val.val u <;> by_cases hb : G.Adj b.val.val u
      · simp only [send,dite_eq_left ha,dite_eq_left hb,Sum.inl.injEq] at eq
        exact Subtype.ext (congrArg (fun x : Fan=>x.val) eq)
      · simp [send,ha,hb] at eq
      · simp [send,ha,hb] at eq
      simp only [send,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq] at eq
      exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥used=>x.val) eq))
    have bound:=Fintype.card_le_of_injective send inj
    rw [Fintype.card_sum,Fintype.card_coe] at bound
    have enough:=minimum v
    have split := degree_split P v
    have cp := contacts_bound P v
    change outsideContacts P v≤Fintype.card Fan+used.card at bound
    omega
  obtain ⟨x₁,first,offX₁,_⟩ := choose 0 2 rfl true ∅ (by simp)
  obtain ⟨y₁,a,offY₁,avoidY₁⟩ := choose 1 3 rfl false {x₁.val} (by simp)
  obtain ⟨x₂,b,offX₂,avoidX₂⟩ := choose 0 2 rfl true {x₁.val,y₁.val} (Finset.card_insert_le _ _ |>.trans (by simp))
  obtain ⟨y₂,last,offY₂,avoidY₂⟩ := choose 1 3 rfl false {x₁.val,y₁.val,x₂.val}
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
  have firstLink:=linked nyx.symm x₁.property y₁.property first a.symm offX₁ offY₁
  have secondLink:=linked nx₂y x₂.property y₁.property b a.symm offX₂ offY₁
  have thirdLink:=linked ny₂x₂.symm x₂.property y₂.property b last.symm offX₂ offY₂
  apply absent
  refine (even22PathFromList%) P 0 3 [P.vertex 0,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex 3]
    (by decide) (by change 3<0+5;decide) (by change 0+5≤3+2;decide) ?_ rfl rfl rfl ?_
  · refine ⟨?_,.cons first (.cons firstLink
        (.cons secondLink.symm (.cons thirdLink (.cons last.symm (.single _)))))⟩
    have endpoints : P.vertex 0≠P.vertex 3 :=
      fun eq=>(by decide : (0 : Fin 9)≠3) (P.injective eq)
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

theorem extend {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 37≤δ) (dense : Fintype.card V+10≤4*δ)
    (P : Path G.Adj 9) : Extends P :=
  extend_stock35 G minimum (by omega) dense P

#print axioms extend_stock35
#print axioms extend
end Erdos556External.Even22PathEight10
