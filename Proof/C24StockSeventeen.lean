module
import all C24WindowStock
import all C24StockAlternation
import all C24StockParity

namespace Erdos556External.C24StockSeventeen
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
open ShortExteriorSplice (ExtendsBy)
open C24WindowStock
open C24StockLocal (pt)
open scoped Classical
set_option autoImplicit false
universe u

private abbrev label (n : Nat) : Fin 16 := Fin.ofNat 16 n

private theorem label_eq {n : Nat} (h : n < 16) : label n=⟨n,h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

private theorem sparse_pair {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 16)
    (i j : Fin 16) (different : i≠j) (missing : ¬G.Adj (P.vertex i) (P.vertex j)) :
    ¬CompleteAt G P i ∧ ¬CompleteAt G P j :=
  ⟨fun degree=>missing (degree j different),fun degree=>missing (degree i different.symm).symm⟩

theorem extend {V : Type u} [Fintype V] {margin links : Nat}
    (G : SimpleGraph V) (P : Path G.Adj 16) (minimum : ∀ v,17 ≤ degree G.Adj v)
    (dense : Fintype.card V+margin ≤ 68) (positive : 1 ≤ margin)
    (network : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected) (linked : 8 < links)
    (room : Nat.card (Outside P) < 49) : ExtendsBy P 8 := by
  classical
  by_contra absent
  have connected := (ShortExteriorConnectivity.extend_or_preconnected
    G P network linked minimum (by omega : Nat.card (Outside P) < 6*(17-(15+2)/2+1)))
    |>.resolve_left (by
      rintro ⟨d,pos,bounded,R,first,last⟩
      exact absent ⟨d,pos,by omega,R,first,last⟩)
  have getFan (i : Nat) (lo : 1 ≤ i) (roof : i+3 ≤ 15) :
      (fan G P i (by omega)).card ≤ 1 := by
    have paid := C24InteriorFan.cap G P (Or.inr rfl) (by decide : 17 ≤ 17) minimum connected
      absent (room : Nat.card (Outside P) < 4*(17-(15+2)/2+1)+(if 15=14 then 10 else 9))
      i lo roof
    rwa [fan_eq G P i (by omega)] at paid
  let fanAt (i : Nat) := neighbors G P (label i) ∩ neighbors G P (label (i+2))
  let active (i : Nat) := (fanAt i).Nonempty
  let complete (i : Nat) := CompleteAt G P (label i)
  have convertFan (i : Nat) (h : i+2 ≤ 15) : fanAt i=fan G P i h := by
    unfold fanAt fan
    rw [label_eq (by omega : i < 16),label_eq (by omega : i+2 < 16)]
  have bridgeRoom : 15+3-margin < 2*(17-(15+2)/2) := by omega
  have forbidsBoth (i : Nat) (h : i+3 ≤ 15) (lower : 1 ≤ i) (upper : i ≤ 11)
      (bigL : 2 ≤ (leftChoices G P i h).card) (bigR : 2 ≤ (rightChoices G P i h).card) : False := by
    have pair := match_or_doubleton G P i h minimum (by decide : 15+1 < 17)
      dense bridgeRoom connected absent bigL bigR
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (leftChoices G P i h).card by omega)
    have other : z∈rightChoices G P i h := pair.1 ▸ hz
    have enter := (mem_left G P i h z).mp hz |>.1
    have leave := (mem_right G P i h z).mp other |>.1
    by_cases first : i=1
    · subst i
      have miss := C24StockLocal.miss_after_three (i:=1) G P (by decide) absent z enter leave
      have degrees := sparse_pair G P (2:Fin 16) 5 (by decide) miss
      exact three_enough G P 2 (by decide) minimum (by decide : 15+1 < 17) dense bridgeRoom connected
        absent (extra_neighbor G P minimum 2 degrees.1) (extra_neighbor G P minimum 5 degrees.2)
        (getFan 2 (by decide) (by decide)) (getFan 3 (by decide) (by decide))
    let j := i-1
    have succ : j+1=i := by dsimp [j];omega
    have endEq : j+4=i+3 := by omega
    have left : G.Adj (pt P (j+1) (by omega)) z.val := by
      change G.Adj (P.vertex ⟨j+1,by omega⟩) z.val
      rwa [show (⟨j+1,by omega⟩ : Fin 16)=⟨i,by omega⟩ from Fin.ext succ]
    have right : G.Adj z.val (pt P (j+4) (by omega)) := by
      change G.Adj z.val (P.vertex ⟨j+4,by omega⟩)
      rwa [show (⟨j+4,by omega⟩ : Fin 16)=⟨i+3,by omega⟩ from Fin.ext endEq]
    have miss := C24StockLocal.miss_before_three (i:=j) G P (by omega) absent z left right
    have degrees := sparse_pair G P ⟨j,by omega⟩ ⟨j+3,by omega⟩
      (fun eq=>by have h := congrArg Fin.val eq; change j=j+3 at h;omega) miss
    exact three_enough G P j (by omega) minimum (by decide : 15+1 < 17) dense bridgeRoom connected
      absent (extra_neighbor G P minimum _ degrees.1) (extra_neighbor G P minimum _ degrees.2)
      (getFan j (by dsimp [j];omega) (by omega)) (getFan (j+1) (by omega) (by omega))
  have every (i : Nat) (lo : 1 ≤ i) (roof : i ≤ 11) :
      (active i ∧ ¬active (i+1) ∧ complete i) ∨
      (¬active i ∧ active (i+1) ∧ complete (i+3)) := by
    have h : i+3 ≤ 15 := by omega
    have fanL := getFan i lo (by omega)
    have fanR := getFan (i+1) (by omega) (by omega)
    have ⟨sumL,sumR⟩ := count_choices G P i h
    have left := two_neighbors G P minimum ⟨i,by omega⟩
    have right := two_neighbors G P minimum ⟨i+3,by omega⟩
    have atMost := at_most_one_fan G P i h absent
    have lowerActive : active i ↔ 0 < (fan G P i (by omega)).card := by
      dsimp only [active]
      rw [convertFan i (by omega),Finset.card_pos]
    have upperActive : active (i+1) ↔ 0 < (fan G P (i+1) (by omega)).card := by
      dsimp only [active]
      rw [convertFan (i+1) (by omega),Finset.card_pos]
    by_cases enoughLeft : 2 ≤ (leftChoices G P i h).card
    · have shortRight : (rightChoices G P i h).card < 2 := by
        by_contra! enoughRight
        exact forbidsBoth i h lo roof enoughLeft enoughRight
      refine Or.inr ⟨fun yes=>?_,upperActive.mpr (by omega),?_⟩
      · have pos := lowerActive.mp yes
        rcases atMost with zero|zero <;> omega
      by_contra weak
      have noComplete : ¬CompleteAt G P ⟨i+3,by omega⟩ := by
        change ¬CompleteAt G P (label (i+3)) at weak
        rw [label_eq (by omega : i+3 < 16)] at weak
        exact weak
      have extra := extra_neighbor G P minimum _ noComplete
      omega
    refine Or.inl ⟨lowerActive.mpr (by omega),fun yes=>?_,?_⟩
    · have pos := upperActive.mp yes
      rcases atMost with zero|zero <;> omega
    by_contra weak
    have noComplete : ¬CompleteAt G P ⟨i,by omega⟩ := by
      change ¬CompleteAt G P (label i) at weak
      rw [label_eq (by omega : i < 16)] at weak
      exact weak
    have extra := extra_neighbor G P minimum _ noComplete
    omega
  rcases C24StockAlternation.complete_class active complete every with ⟨oddFan,odd⟩|⟨evenFan,even⟩
  · let Q := reversed (fun _ _ e=>e.symm) P
    have rev_no : ¬ExtendsBy Q 8 := by
      rintro ⟨d,positive,bounded,R,first,last⟩
      let S := reversed (fun _ _ e=>e.symm) R
      have end0 : S.vertex 0=P.vertex 0 := by
        change R.vertex (Fin.last (15+d))=P.vertex 0
        exact last
      have ending : S.vertex (Fin.last (15+d))=P.vertex (Fin.last 15) := by
        change R.vertex ⟨15+d-(15+d),by omega⟩=P.vertex (Fin.last 15)
        simp only [Nat.sub_self]
        exact first
      exact absent ⟨d,positive,bounded,S,end0,ending⟩
    have rev_even (a : Fin 16) (ha : C24StockParity.evenInner a) (b : Fin 16) (ne : a≠b) :
        G.Adj (Q.vertex a) (Q.vertex b) := by
      have aBound := a.isLt
      have parts := ha.1
      have no0 := ha.2
      let t : Fin 7 := ⟨(15-a.val)/2,by omega⟩
      have index : label (2*t.val+1)=⟨15-a.val,by omega⟩ := by
        rw [label_eq (by dsimp [t];omega)]
        exact Fin.ext (by dsimp only [t];omega)
      have completeA := odd t
      change CompleteAt G P (label (2*t.val+1)) at completeA
      rw [index] at completeA
      exact completeA _ (fun eq=>ne (Fin.ext (by
        have h:=congrArg Fin.val eq
        change 15-a.val=15-b.val at h
        have hb := b.isLt
        omega)))
    have oddNonempty : (fan G P 11 (by decide)).Nonempty := by
      change (fanAt 11).Nonempty at oddFan
      rwa [convertFan 11 (by decide)] at oddFan
    obtain ⟨w,hw⟩ := oddNonempty
    have ports := (mem_fan G P 11 (by decide) w).mp hw
    let v : Outside Q := ⟨w.val,fun j=>w.property ⟨15-j.val,by have h := j.isLt;omega⟩⟩
    have first : G.Adj (Q.vertex 2) v.val := ports.2
    have last : G.Adj v.val (Q.vertex 4) := ports.1.symm
    have revRoom : Nat.card (Outside Q) < 54 := by
      have raw := card_outside P
      have rev := card_outside Q
      rw [Nat.card_eq_fintype_card] at room ⊢
      omega
    exact C24StockParity.independent_class_impossible G Q minimum revRoom rev_even rev_no v first last
  have evenComplete (a : Fin 16) (ha : C24StockParity.evenInner a) (b : Fin 16) (ne : a≠b) :
      G.Adj (P.vertex a) (P.vertex b) := by
    have aBound := a.isLt
    have parts := ha.1
    have no0 := ha.2
    let t : Fin 7 := ⟨(a.val-2)/2,by omega⟩
    have index : label (2*t.val+2)=a := by
      rw [label_eq (by dsimp [t];omega)]
      exact Fin.ext (by dsimp only [t];omega)
    have completeA := even t
    change CompleteAt G P (label (2*t.val+2)) at completeA
    rw [index] at completeA
    exact completeA b ne
  have present : (fan G P 2 (by decide)).Nonempty := by
    change (fanAt 2).Nonempty at evenFan
    rwa [convertFan 2 (by decide)] at evenFan
  obtain ⟨w,hw⟩ := present
  have ports := (mem_fan G P 2 (by decide) w).mp hw
  exact C24StockParity.independent_class_impossible G P minimum (by omega) evenComplete absent w
    ports.1 ports.2.symm

#print axioms extend
end Erdos556External.C24StockSeventeen
