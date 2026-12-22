module
import all C24StockMatching
import all C24InteriorFan
import all C28FirstPathChords

namespace Erdos556External.C24WindowStock
open SimpleGraph Erdos556.OddWindows TwoPathExtension
open C24StockLocal (pt)
open ShortExteriorSplice (ExtendsBy)
open scoped Classical
set_option autoImplicit false
universe u

noncomputable def neighbors {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Fin (p+1)) : Finset (Outside P) :=
  Finset.univ.filter fun z=>G.Adj (P.vertex i) z.val

@[simp] theorem mem_neighbors {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Fin (p+1)) (z : Outside P) :
    z∈neighbors G P i ↔ G.Adj (P.vertex i) z.val := by simp [neighbors]

def CompleteAt {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (i : Fin (p+1)) : Prop :=
  ∀ j : Fin (p+1),i≠j → G.Adj (P.vertex i) (P.vertex j)

noncomputable def fan {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+2 ≤ p) : Finset (Outside P) :=
  neighbors G P ⟨i,by omega⟩ ∩ neighbors G P ⟨i+2,by omega⟩

@[simp] theorem mem_fan {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+2 ≤ p) (z : Outside P) :
    z∈fan G P i h ↔ G.Adj (pt P i (by omega)) z.val ∧ G.Adj (pt P (i+2) h) z.val := by
  simp [fan,pt]

theorem fan_eq {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+2 ≤ p) :
    Nat.card {z : Outside P // G.Adj (pt P i (by omega)) z.val ∧ G.Adj (pt P (i+2) h) z.val}=
      (fan G P i h).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (fun z=>mem_fan G P i h z)

theorem two_neighbors {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (minimum : ∀ v,δ ≤ degree G.Adj v) (i : Fin (p+1)) :
    δ-p ≤ (neighbors G P i).card := by
  classical
  have cap := contacts_at_vertex_bound (fun _ adj=>G.irrefl adj) P i
  have total := degree_split P (P.vertex i)
  have degree := minimum (P.vertex i)
  have count : outsideContacts P (P.vertex i)=(neighbors G P i).card :=
    Fintype.card_of_subtype _ (fun z=>mem_neighbors G P i z)
  omega

theorem extra_neighbor {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (minimum : ∀ v,δ ≤ degree G.Adj v) (i : Fin (p+1))
    (notComplete : ¬CompleteAt G P i) : δ+1-p ≤ (neighbors G P i).card := by
  classical
  obtain ⟨j,bad⟩ := not_forall.mp notComplete
  obtain ⟨different,missing⟩ := not_imp.mp bad
  have cap := C28FirstPathChords.contacts_lt G P i j different missing
  have total := degree_split P (P.vertex i)
  have degree := minimum (P.vertex i)
  have count : outsideContacts P (P.vertex i)=(neighbors G P i).card :=
    Fintype.card_of_subtype _ (fun z=>mem_neighbors G P i z)
  omega

noncomputable def leftChoices {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) : Finset (Outside P) :=
  neighbors G P ⟨i,by omega⟩ \ fan G P i (by omega)

noncomputable def rightChoices {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) : Finset (Outside P) :=
  neighbors G P ⟨i+3,by omega⟩ \ fan G P (i+1) (by omega)

@[simp] theorem mem_left {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) (z : Outside P) :
    z∈leftChoices G P i h ↔ G.Adj (pt P i (by omega)) z.val ∧ ¬G.Adj z.val (pt P (i+2) (by omega)) := by
  simp only [leftChoices,Finset.mem_sdiff,mem_fan,mem_neighbors,pt]
  constructor
  · rintro ⟨left,right⟩
    exact ⟨left,fun e=>right ⟨left,e.symm⟩⟩
  rintro ⟨left,right⟩
  exact ⟨left,fun e=>right e.2.symm⟩

@[simp] theorem mem_right {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) (z : Outside P) :
    z∈rightChoices G P i h ↔ G.Adj z.val (pt P (i+3) h) ∧ ¬G.Adj z.val (pt P (i+1) (by omega)) := by
  simp only [rightChoices,Finset.mem_sdiff,mem_fan,mem_neighbors,pt]
  constructor
  · rintro ⟨right,left⟩
    exact ⟨right.symm,fun e=>left ⟨e.symm,right⟩⟩
  rintro ⟨right,left⟩
  exact ⟨right.symm,fun e=>left e.1.symm⟩

theorem count_choices {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) :
    (leftChoices G P i h).card+(fan G P i (by omega)).card=(neighbors G P ⟨i,by omega⟩).card ∧
      (rightChoices G P i h).card+(fan G P (i+1) (by omega)).card=(neighbors G P ⟨i+3,by omega⟩).card := by
  classical
  constructor
  · unfold leftChoices
    have subsetLeft : fan G P i (by omega)⊆neighbors G P ⟨i,by omega⟩ :=
      Finset.inter_subset_left
    rw [Finset.card_sdiff_of_subset subsetLeft]
    exact Nat.sub_add_cancel (Finset.card_le_card subsetLeft)
  unfold rightChoices
  rw [Finset.card_sdiff_of_subset (show fan G P (i+1) (by omega)⊆neighbors G P ⟨i+3,by omega⟩ from
    Finset.inter_subset_right)]
  exact Nat.sub_add_cancel (Finset.card_le_card (show fan G P (i+1) (by omega)⊆
    neighbors G P ⟨i+3,by omega⟩ from Finset.inter_subset_right))

theorem at_most_one_fan {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) (absent : ¬ExtendsBy P 8) :
    (fan G P i (by omega)).card=0 ∨ (fan G P (i+1) (by omega)).card=0 := by
  classical
  by_contra! both
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (fan G P i (by omega)).card by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (fan G P (i+1) (by omega)).card by omega)
  rw [mem_fan] at hx hy
  exact absent (C24StockLocal.both_fans G P h x y hx.1 hx.2.symm hy.1 hy.2.symm)

theorem match_or_doubleton {V : Type u} [Fintype V] {p δ margin : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) (minimum : ∀ v,δ ≤ degree G.Adj v)
    (stock : p+1 < δ) (density : Fintype.card V+margin ≤ 4*δ)
    (room : p+3-margin < 2*(δ-(p+2)/2))
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected) (absent : ¬ExtendsBy P 8)
    (twoLeft : 2 ≤ (leftChoices G P i h).card) (twoRight : 2 ≤ (rightChoices G P i h).card) :
    leftChoices G P i h=rightChoices G P i h ∧ (leftChoices G P i h).card=2 := by
  apply C24StockMatching.small_union G P h absent _ _ twoLeft twoRight
  · exact fun x hx=>(mem_left G P i h x).mp hx |>.1
  · exact fun y hy=>(mem_right G P i h y).mp hy |>.1
  intro x hx y hy different
  have X := (mem_left G P i h x).mp hx
  have Y := (mem_right G P i h y).mp hy
  exact C24ShortWindowBridge.linked G minimum stock density room P i h connected absent
    x y (fun eq=>different (Subtype.ext eq)) X.1 Y.1 X.2 Y.2

theorem three_enough {V : Type u} [Fintype V] {p δ margin : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Nat) (h : i+3 ≤ p) (minimum : ∀ v,δ ≤ degree G.Adj v)
    (stock : p+1 < δ) (density : Fintype.card V+margin ≤ 4*δ)
    (room : p+3-margin < 2*(δ-(p+2)/2))
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected) (absent : ¬ExtendsBy P 8)
    (threeLeft : 3 ≤ (neighbors G P ⟨i,by omega⟩).card)
    (threeRight : 3 ≤ (neighbors G P ⟨i+3,by omega⟩).card)
    (fanL : (fan G P i (by omega)).card ≤ 1) (fanR : (fan G P (i+1) (by omega)).card ≤ 1) :
    False := by
  have count := count_choices G P i h
  have found := match_or_doubleton G P i h minimum stock density room connected absent
    (by have := count.1;omega) (by have := count.2;omega)
  have equal := congrArg Finset.card found.1
  rcases at_most_one_fan G P i h absent with noL|noR
  · have h1 := count.1
    have h2 := found.2
    omega
  have h1 := count.2
  have h2 := found.2
  omega

theorem at_stock {V : Type u} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (short : p=14 ∨ p=15) (stock : p+3 ≤ δ)
    (minimum : ∀ v,δ ≤ degree G.Adj v) (density : Fintype.card V+margin ≤ 4*δ)
    (network : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected) (enough : (p+2)/2 < links)
    (bridgeRoom : p+3-margin < 2*(δ-(p+2)/2))
    (room : Nat.card (Outside P) < 4*(δ-(p+2)/2+1)+(if p=14 then 10 else 9)) :
    ExtendsBy P (23-p) := by
  classical
  by_contra apart
  have noEight : ¬ExtendsBy P 8 := by
    rintro ⟨d,pos,size,Q,first,last⟩
    exact apart ⟨d,pos,by rcases short with rfl|rfl <;> omega,Q,first,last⟩
  have outsideRoom : Nat.card (Outside P) < 6*(δ-(p+2)/2+1) := by
    rcases short with rfl|rfl <;> dsimp at room ⊢ <;> omega
  have connected := (ShortExteriorConnectivity.extend_or_preconnected
    G P network enough minimum outsideRoom).resolve_left (by
      rintro ⟨d,pos,size,Q,first,last⟩
      exact noEight ⟨d,pos,by omega,Q,first,last⟩)
  have pFloor : 14 ≤ p := by rcases short with rfl|rfl <;> decide
  have left := C24InteriorFan.cap G P short (by omega) minimum connected apart room 1 (by decide) (by omega)
  have right := C24InteriorFan.cap G P short (by omega) minimum connected apart room 2 (by decide) (by omega)
  rw [fan_eq G P 1 (by omega)] at left
  rw [fan_eq G P 2 (by omega)] at right
  exact three_enough G P 1 (by omega) minimum (by omega) density bridgeRoom connected noEight
    ((show 3 ≤ δ-p by omega).trans (two_neighbors G P minimum ⟨1,by omega⟩))
    ((show 3 ≤ δ-p by omega).trans (two_neighbors G P minimum ⟨4,by omega⟩))
    left right

#print axioms at_stock
end Erdos556External.C24WindowStock
