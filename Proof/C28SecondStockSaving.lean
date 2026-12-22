module
public meta import Lean.PrivateName
import all C32ExtendedShortConnectivity
import all C30ShortMargin
import all C28FirstPathChords

namespace Erdos556External.C28SecondStockSaving

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c28SecondStockPrivate%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C32ExtendedShortConnectivity name.getId))

macro "c28SecondStockOldMargin%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30ShortMargin
    `Erdos556External.C30ShortMargin.linked))

macro "c28SecondStockFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem extend_with_link {V : Type u} [Fintype V] {δ p fan : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (fanPositive : 1≤fan) (enough : p+fan+2≤δ)
    (counted : Fintype.card V-(p+1)<(fan+1)*(δ-(p+2)/2))
    (P : Path G.Adj (p+1)) (pLong : 3≤p)
    (join : ¬C36PathGrowth.ExtendsShort P → ∀ (x y : Outside P),x.val≠y.val →
      G.Adj (P.vertex ⟨0,by omega⟩) x.val → G.Adj y.val (P.vertex ⟨3,by omega⟩) →
      ¬G.Adj x.val (P.vertex ⟨2,by omega⟩) → ¬G.Adj y.val (P.vertex ⟨1,by omega⟩) →
      G.Adj x.val y.val) : C36PathGrowth.ExtendsShort P := by
  classical
  by_contra noGrowth
  have absent : ¬Extends P := fun extension=>noGrowth (C36PathGrowth.of_extends extension)
  have joined := join noGrowth
  let fans (i j : Fin (p+1)) := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
  have fanBound (i j : Fin (p+1)) (gap : j.val=i.val+2) : Fintype.card (fans i j)≤fan :=
    (c28SecondStockPrivate% Erdos556External.C32ExtendedShortConnectivity.fan_cap) G P absent minimum counted i j gap
  have choose (i j : Fin (p+1)) (left : Bool) (used : Finset V)
      (room : contacts P (P.vertex (if left then i else j))+Fintype.card (fans i j)+used.card<δ) :
      let v := P.vertex (if left then i else j)
      let u := P.vertex (if left then j else i)
      ∃ x : Outside P,G.Adj v x.val ∧ ¬G.Adj x.val u ∧ x.val∉used := by
    dsimp only
    let v := P.vertex (if left then i else j)
    let u := P.vertex (if left then j else i)
    let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
    let A := {x : Outside P // G.Adj v x.val}
    by_contra! none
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
    change outsideContacts P v≤Fintype.card Fan+used.card at bound
    change contacts P v+Fintype.card Fan+used.card<δ at room
    omega
  let i₀ : Fin (p+1) := ⟨0,by omega⟩
  let i₁ : Fin (p+1) := ⟨1,by omega⟩
  let i₂ : Fin (p+1) := ⟨2,by omega⟩
  let i₃ : Fin (p+1) := ⟨3,by omega⟩
  let X (x : Outside P) : Prop := G.Adj (P.vertex i₀) x.val ∧ ¬G.Adj x.val (P.vertex i₂)
  let Y (y : Outside P) : Prop := G.Adj (P.vertex i₃) y.val ∧ ¬G.Adj y.val (P.vertex i₁)
  have leftCap := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) P i₀
  have rightCap := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) P i₃
  have leftFans := fanBound i₀ i₂ rfl
  have rightFans := fanBound i₁ i₃ rfl
  have leftRoom : contacts P (P.vertex i₀)+Fintype.card (fans i₀ i₂)+1<δ := by omega
  have rightRoom : contacts P (P.vertex i₃)+Fintype.card (fans i₁ i₃)+1<δ := by omega
  have reserve :
      contacts P (P.vertex i₀)+Fintype.card (fans i₀ i₂)+2<δ ∨
      contacts P (P.vertex i₃)+Fintype.card (fans i₁ i₃)+2<δ := by
    by_cases firstChord : G.Adj (P.vertex i₀) (P.vertex i₂)
    · by_cases secondChord : G.Adj (P.vertex i₁) (P.vertex i₃)
      · have ⟨noFans,_⟩ := C28FirstPathChords.absent_fans G P pLong noGrowth firstChord secondChord
        have empty : IsEmpty (fans i₀ i₂) := ⟨fun x=>noFans x.val x.property.1 x.property.2.symm⟩
        have zero : Fintype.card (fans i₀ i₂)=0 := Fintype.card_eq_zero_iff.mpr empty
        exact Or.inl (by omega)
      have one := C28FirstPathChords.contacts_lt G P i₃ i₁ (by intro eq; have h := congrArg Fin.val eq; change 3=1 at h; omega) (fun h=>secondChord h.symm)
      exact Or.inr (by omega)
    have one := C28FirstPathChords.contacts_lt G P i₀ i₂ (by intro eq; have h := congrArg Fin.val eq; change 0=2 at h; omega) firstChord
    exact Or.inl (by omega)
  have pickX (used : Finset V) (enough : contacts P (P.vertex i₀)+Fintype.card (fans i₀ i₂)+used.card<δ) :
      ∃ x,X x ∧ x.val∉used := by
    obtain ⟨x,hit,off,fresh⟩ := choose i₀ i₂ true used enough
    exact ⟨x,⟨hit,off⟩,fresh⟩
  have pickY (used : Finset V) (enough : contacts P (P.vertex i₃)+Fintype.card (fans i₁ i₃)+used.card<δ) :
      ∃ x,Y x ∧ x.val∉used := by
    obtain ⟨x,hit,off,fresh⟩ := choose i₁ i₃ false used enough
    exact ⟨x,⟨hit,off⟩,fresh⟩
  have pickPair (u v : V) : ({u,v} : Finset V).card≤2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have chooseFour : ∃ x₁ y₁ x₂ y₂, X x₁ ∧ Y y₁ ∧ X x₂ ∧ Y y₂ ∧
      y₁.val≠x₁.val ∧ x₂.val≠x₁.val ∧ x₂.val≠y₁.val ∧ y₂.val≠x₁.val ∧ y₂.val≠y₁.val := by
    rcases reserve with moreL|moreR
    · obtain ⟨y₁,yHead,_⟩ := pickY ∅ (by simpa using (show contacts P (P.vertex i₃)+Fintype.card (fans i₁ i₃)+0<δ from by omega))
      obtain ⟨y₂,yTail,freshY⟩ := pickY {y₁.val} (by simpa using rightRoom)
      obtain ⟨x₁,xHead,freshX⟩ := pickX {y₁.val,y₂.val} (by have := pickPair y₁.val y₂.val;omega)
      obtain ⟨x₂,xTail,freshX₂⟩ := pickX {x₁.val,y₁.val} (by have := pickPair x₁.val y₁.val;omega)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at freshX freshX₂
      exact ⟨x₁,y₁,x₂,y₂,xHead,yHead,xTail,yTail,(Ne.symm freshX.1),freshX₂.1,freshX₂.2,(Ne.symm freshX.2),by simpa using freshY⟩
    obtain ⟨x₁,xHead,_⟩ := pickX ∅ (by simpa using (show contacts P (P.vertex i₀)+Fintype.card (fans i₀ i₂)+0<δ from by omega))
    obtain ⟨x₂,xTail,freshX⟩ := pickX {x₁.val} (by simpa using leftRoom)
    obtain ⟨y₁,yHead,freshY⟩ := pickY {x₁.val,x₂.val} (by have := pickPair x₁.val x₂.val;omega)
    obtain ⟨y₂,yTail,freshY₂⟩ := pickY {x₁.val,y₁.val} (by have := pickPair x₁.val y₁.val;omega)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at freshY freshY₂
    exact ⟨x₁,y₁,x₂,y₂,xHead,yHead,xTail,yTail,freshY.1,by simpa using freshX,(Ne.symm freshY.2),freshY₂.1,freshY₂.2⟩
  obtain ⟨x₁,y₁,x₂,y₂,⟨first,offX₁⟩,⟨a,offY₁⟩,⟨b,offX₂⟩,⟨last,offY₂⟩,
    nyx,nx₂x,nx₂y,ny₂x,ny₂y⟩ := chooseFour
  have firstLink:=joined x₁ y₁ nyx.symm first a.symm offX₁ offY₁
  have secondLink:=joined x₂ y₁ nx₂y b a.symm offX₂ offY₁
  by_cases same : y₂.val=x₂.val
  · apply absent
    have tail : G.Adj x₂.val (P.vertex ⟨3,by omega⟩) := same ▸ last.symm
    refine (c28SecondStockFromList%) P ⟨0,by omega⟩ ⟨3,by omega⟩
      [P.vertex ⟨0,by omega⟩,x₁.val,y₁.val,x₂.val,P.vertex ⟨3,by omega⟩]
      (by change 0<3;decide) (by change 3<0+4;decide) (by change 0+4≤3+2;decide) ?_ rfl rfl rfl ?_
    · refine ⟨?_,.cons first (.cons firstLink (.cons secondLink.symm (.cons tail (.single _))))⟩
      have endpoints : P.vertex ⟨0,by omega⟩≠P.vertex ⟨3,by omega⟩ :=
        fun eq=>by have h:=congrArg Fin.val (P.injective eq);change 0=3 at h;omega
      simp [List.nodup_cons,x₁.property,y₁.property,x₂.property,
        fun k=>(x₁.property k).symm,fun k=>(y₁.property k).symm,
        fun k=>(x₂.property k).symm,nyx.symm,nx₂x.symm,nx₂y.symm]
      exact endpoints
    intro v mem notStart notFinish k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact False.elim (notStart rfl)
    · exact x₁.property k
    · exact y₁.property k
    · exact x₂.property k
    exact False.elim (notFinish rfl)
  have ny₂x₂ : y₂.val≠x₂.val := same
  have thirdLink:=joined x₂ y₂ ny₂x₂.symm b last.symm offX₂ offY₂
  apply absent
  refine (c28SecondStockFromList%) P ⟨0,by omega⟩ ⟨3,by omega⟩ [P.vertex ⟨0,by omega⟩,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex ⟨3,by omega⟩]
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

macro "c28SecondStockOldLink%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Even20ShortConnectivity `Erdos556External.Even20ShortConnectivity.linked))

theorem extend_of_budget {V : Type u} [Fintype V] {δ p margin links fan : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (fanPositive : 1≤fan) (enough : p+fan+2≤δ)
    (counted : Fintype.card V-(p+1)<(fan+1)*(δ-(p+2)/2))
    (dense : Fintype.card V+margin≤4*δ) (budget : 2*p+4<links+margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) : C36PathGrowth.ExtendsShort P :=
  extend_with_link G minimum fanPositive enough counted P pLong (fun noGrowth x y different first last offX offY =>
    (c28SecondStockOldLink%) G minimum (by omega) dense budget connected P pLong
      (fun extension=>noGrowth (C36PathGrowth.of_extends extension))
      x y different first last offX offY)

theorem extend_of_margin {V : Type u} [Fintype V] {δ p margin fan : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (fanPositive : 1≤fan) (enough : p+fan+2≤δ)
    (counted : Fintype.card V-(p+1)<(fan+1)*(δ-(p+2)/2))
    (dense : Fintype.card V+margin≤4*δ) (room : p+2≤margin)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) : C36PathGrowth.ExtendsShort P :=
  extend_with_link G minimum fanPositive enough counted P pLong (fun noGrowth x y different first last offX offY =>
    (c28SecondStockOldMargin%) G minimum dense room P pLong
      (fun extension=>noGrowth (C36PathGrowth.of_extends extension)) x y different first last offX offY)

#print axioms extend_of_budget
#print axioms extend_of_margin
end Erdos556External.C28SecondStockSaving
