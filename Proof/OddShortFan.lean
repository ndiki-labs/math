module
public meta import Lean.PrivateName
import all C41TriangleShortConnectivity

namespace Erdos556External.OddShortFan
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u

macro "oddShortLinked%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C41TriangleShortConnectivity `Erdos556External.C41TriangleShortConnectivity.linked))

private theorem fan_cap {V : Type u} [Fintype V] {δ p margin : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) (minimum : ∀ v,δ≤degree G.Adj v)
    (gapBudget : 5*((p+2)/2)<δ+p+1+margin) (dense : Fintype.card V+margin≤4*δ)
    (i j : Fin (p+1)) (gap : j.val=i.val+2) :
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
      refine (even21FromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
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
  have per (x : Fan) : δ-(p+2)/2≤Fintype.card {z : Outside P // G.Adj x.val.val z.val} := by
    have total := degree_split P x.val.val
    have inside := BicycleLengthBound.contacts_sparse G P absent x.val.val x.val.property
    have lower := minimum x.val.val
    change δ-(p+2)/2≤outsideContacts P x.val.val
    omega
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Fan)) (fun x _=>per x)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
  change Fintype.card Fan≤4
  by_contra! large
  have low : 5*(δ-(p+2)/2)≤Fintype.card Fan*(δ-(p+2)/2) := Nat.mul_le_mul_right _ (by omega)
  have order := card_outside P
  omega

theorem extend {V : Type u} [Fintype V] {δ p margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : p+9≤δ)
    (gapBudget : 5*((p+2)/2)<δ+p+1+margin) (dense : Fintype.card V+margin≤4*δ) (budget : 2*p+4<links+margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) : Extends P := by
  classical
  by_contra absent
  have joined (x y : Outside P) (different : x.val≠y.val)
      (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
      (offX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (offY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩)) :
      G.Adj x.val y.val :=
    oddShortLinked% G minimum (by omega) dense budget connected P pLong absent x y different first last offX offY
  have choose (i j : Fin (p+1)) (gap : j.val=i.val+2) (left : Bool) (used : Finset V)
      (usedSmall : used.card≤3) :
      let v := P.vertex (if left then i else j)
      let u := P.vertex (if left then j else i)
      ∃ x : Outside P,G.Adj v x.val ∧ ¬G.Adj x.val u ∧ x.val∉used := by
    dsimp only
    let v := P.vertex (if left then i else j)
    let u := P.vertex (if left then j else i)
    let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
    let A := {x : Outside P // G.Adj v x.val}
    by_contra! none
    have cap : Fintype.card Fan≤4 := fan_cap G P absent minimum gapBudget dense i j gap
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
  obtain ⟨x₁,first,offX₁,_⟩ := choose ⟨0,by omega⟩ ⟨2,by omega⟩ rfl true ∅ (by simp)
  obtain ⟨y₁,a,offY₁,avoidY₁⟩ := choose ⟨1,by omega⟩ ⟨3,by omega⟩ rfl false {x₁.val} (by simp)
  obtain ⟨x₂,b,offX₂,avoidX₂⟩ := choose ⟨0,by omega⟩ ⟨2,by omega⟩ rfl true {x₁.val,y₁.val} (Finset.card_insert_le _ _ |>.trans (by simp))
  obtain ⟨y₂,last,offY₂,avoidY₂⟩ := choose ⟨1,by omega⟩ ⟨3,by omega⟩ rfl false {x₁.val,y₁.val,x₂.val}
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
  have firstLink:=joined x₁ y₁ nyx.symm first a.symm offX₁ offY₁
  have secondLink:=joined x₂ y₁ nx₂y b a.symm offX₂ offY₁
  have thirdLink:=joined x₂ y₂ ny₂x₂.symm b last.symm offX₂ offY₂
  apply absent
  refine (even21FromList%) P ⟨0,by omega⟩ ⟨3,by omega⟩ [P.vertex ⟨0,by omega⟩,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex ⟨3,by omega⟩]
    (by change 0<3;decide) (by change 3<0+5;omega) (by change 0+5≤3+2;omega) ?_ rfl rfl rfl ?_
  · refine ⟨?_,.cons first (.cons firstLink
        (.cons secondLink.symm (.cons thirdLink (.cons last.symm (.single _)))))⟩
    have endpoints : P.vertex ⟨0,by omega⟩≠P.vertex ⟨3,by omega⟩ :=
      fun eq=>by
        have h := congrArg Fin.val (P.injective eq)
        change 0=3 at h
        omega
    simp [List.nodup_cons,x₁.property,x₂.property,y₁.property,y₂.property,
      fun k=>(x₁.property k).symm,fun k=>(x₂.property k).symm,
      fun k=>(y₁.property k).symm,fun k=>(y₂.property k).symm,
      nyx.symm,nx₂x.symm,nx₂y.symm,ny₂x.symm,ny₂y.symm,ny₂x₂.symm]
    exact endpoints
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
end Erdos556External.OddShortFan
