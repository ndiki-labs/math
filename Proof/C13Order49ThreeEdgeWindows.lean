module
import all C13Order49WindowSearch
import all C13Order49ThreeEdgeWindowData

/-! Christian Hissibini, private. Reflected attachment restrictions for
fixed patterns and their schedules on the actual residual path. -/
namespace Erdos556External.C13Order49ThreeEdgeWindows

open RamseyC12 C13ShortestOddRim
open scoped BigOperators
open C12ShortCircumference (relation)
open Erdos556.OddWindows (Path)
open C13Order49AnchorWindows (contacts contact_iff)
open C13Order49WindowSearch (Signature Domains)

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pairEdges : Fin 4 → List (Fin 10 × Fin 10)
  | 0 => [(0,6),(0,9),(1,5)]
  | 1 => [(0,6),(0,9),(1,7)]
  | 2 => [(0,6),(0,9),(2,5)]
  | 3 => [(0,6),(0,9),(2,7)]

def adjacent (mode : Fin 4) (a b : Fin 10) : Bool :=
  decide (a.val/5=b.val/5 ∧ ((a.val+1)%5=b.val%5 ∨ (b.val+1)%5=a.val%5)) ||
  (pairEdges mode).contains (a,b) || (pairEdges mode).contains (b,a)

def core (mode : Fin 4) : RamseyC9.Graph 10 where
  Adj a b := adjacent mode a b=true
  symmetric := by
    intro a b edge
    exact (by decide +kernel : ∀ k : Fin 4,∀ a b : Fin 10,
      adjacent k a b=true → adjacent k b a=true) mode a b edge
  loopless a := (by decide +kernel : ∀ k : Fin 4,∀ a : Fin 10,adjacent k a a≠true) mode a

def active (_mode : Fin 4) (_a : Fin 10) : Bool := true

private def route (mode : Fin 4) (l : Nat) (a b : Fin 10) : Signature 10 :=
  ((C13Order49ThreeEdgeWindowData.routes[mode.val]?.getD #[])[l]?.getD #[])[10*a.val+b.val]?.getD []

private def Valid (mode : Fin 4) (l : Nat) (a b : Fin 10) (w : Signature 10) : Prop :=
  w.length=l+1 ∧ w.Nodup ∧ w.getD 0 a=a ∧ w.getD l a=b ∧
    ∀ i : Fin l,adjacent mode (w.getD i.val a) (w.getD (i.val+1) a)=true

private instance (mode : Fin 4) (l : Nat) (a b : Fin 10) (w : Signature 10) : Decidable (Valid mode l a b w) := by
  unfold Valid
  infer_instance

private theorem route_valid : ∀ mode : Fin 4,∀ l : Fin 11,∀ a b : Fin 10,
    (route mode l.val a b).isEmpty=false→Valid mode l.val a b (route mode l.val a b) := by
  intro mode l
  fin_cases mode <;> fin_cases l <;> decide +kernel

private theorem realise (mode : Fin 4) (l : Nat) (a b : Fin 10) (small : l≤10)
    (present : (route mode l a b).isEmpty=false) : Nonempty ((core mode).SimplePath l a b) := by
  let w := route mode l a b
  obtain ⟨len,distinct,first,last,edges⟩ := route_valid mode ⟨l,by omega⟩ a b present
  change w.length=l+1 at len
  change w.Nodup at distinct
  let f (i : Fin (l+1)) := w.getD i.val a
  refine ⟨⟨f,?_,first,last,edges⟩⟩
  intro i j same
  have hi : i.val<w.length := by rw [len]; exact i.isLt
  have hj : j.val<w.length := by rw [len]; exact j.isLt
  exact Fin.ext ((distinct.getD_inj hi hj).mp same)

def stableSig (mode : Fin 4) (w : Signature 10) : Bool :=
  w.all (fun a => active mode a && w.all (fun b => !(adjacent mode a b)))

private def stableRows : Fin 4 → List (Signature 10)
  | 0 => [
      [0, 2, 5, 7],
      [0, 2, 5, 8],
      [0, 3, 5, 7],
      [0, 3, 5, 8],
      [1, 3, 6, 8],
      [1, 3, 6, 9],
      [1, 3, 7, 9],
      [1, 4, 6, 8],
      [1, 4, 6, 9],
      [1, 4, 7, 9],
      [2, 4, 5, 7],
      [2, 4, 5, 8],
      [2, 4, 6, 8],
      [2, 4, 6, 9],
      [2, 4, 7, 9],
      [0, 2, 5],
      [0, 2, 7],
      [0, 2, 8],
      [0, 3, 5],
      [0, 3, 7],
      [0, 3, 8],
      [0, 5, 7],
      [0, 5, 8],
      [1, 3, 6],
      [1, 3, 7],
      [1, 3, 8],
      [1, 3, 9],
      [1, 4, 6],
      [1, 4, 7],
      [1, 4, 8],
      [1, 4, 9],
      [1, 6, 8],
      [1, 6, 9],
      [1, 7, 9],
      [2, 4, 5],
      [2, 4, 6],
      [2, 4, 7],
      [2, 4, 8],
      [2, 4, 9],
      [2, 5, 7],
      [2, 5, 8],
      [2, 6, 8],
      [2, 6, 9],
      [2, 7, 9],
      [3, 5, 7],
      [3, 5, 8],
      [3, 6, 8],
      [3, 6, 9],
      [3, 7, 9],
      [4, 5, 7],
      [4, 5, 8],
      [4, 6, 8],
      [4, 6, 9],
      [4, 7, 9],
      [0, 2],
      [0, 3],
      [0, 5],
      [0, 7],
      [0, 8],
      [1, 3],
      [1, 4],
      [1, 6],
      [1, 7],
      [1, 8],
      [1, 9],
      [2, 4],
      [2, 5],
      [2, 6],
      [2, 7],
      [2, 8],
      [2, 9],
      [3, 5],
      [3, 6],
      [3, 7],
      [3, 8],
      [3, 9],
      [4, 5],
      [4, 6],
      [4, 7],
      [4, 8],
      [4, 9],
      [5, 7],
      [5, 8],
      [6, 8],
      [6, 9],
      [7, 9],
      [0],
      [1],
      [2],
      [3],
      [4],
      [5],
      [6],
      [7],
      [8],
      [9],
      []]
  | 1 => [
      [0, 2, 5, 7],
      [0, 2, 5, 8],
      [0, 3, 5, 7],
      [0, 3, 5, 8],
      [1, 3, 5, 8],
      [1, 3, 6, 8],
      [1, 3, 6, 9],
      [1, 4, 5, 8],
      [1, 4, 6, 8],
      [1, 4, 6, 9],
      [2, 4, 5, 7],
      [2, 4, 5, 8],
      [2, 4, 6, 8],
      [2, 4, 6, 9],
      [2, 4, 7, 9],
      [0, 2, 5],
      [0, 2, 7],
      [0, 2, 8],
      [0, 3, 5],
      [0, 3, 7],
      [0, 3, 8],
      [0, 5, 7],
      [0, 5, 8],
      [1, 3, 5],
      [1, 3, 6],
      [1, 3, 8],
      [1, 3, 9],
      [1, 4, 5],
      [1, 4, 6],
      [1, 4, 8],
      [1, 4, 9],
      [1, 5, 8],
      [1, 6, 8],
      [1, 6, 9],
      [2, 4, 5],
      [2, 4, 6],
      [2, 4, 7],
      [2, 4, 8],
      [2, 4, 9],
      [2, 5, 7],
      [2, 5, 8],
      [2, 6, 8],
      [2, 6, 9],
      [2, 7, 9],
      [3, 5, 7],
      [3, 5, 8],
      [3, 6, 8],
      [3, 6, 9],
      [3, 7, 9],
      [4, 5, 7],
      [4, 5, 8],
      [4, 6, 8],
      [4, 6, 9],
      [4, 7, 9],
      [0, 2],
      [0, 3],
      [0, 5],
      [0, 7],
      [0, 8],
      [1, 3],
      [1, 4],
      [1, 5],
      [1, 6],
      [1, 8],
      [1, 9],
      [2, 4],
      [2, 5],
      [2, 6],
      [2, 7],
      [2, 8],
      [2, 9],
      [3, 5],
      [3, 6],
      [3, 7],
      [3, 8],
      [3, 9],
      [4, 5],
      [4, 6],
      [4, 7],
      [4, 8],
      [4, 9],
      [5, 7],
      [5, 8],
      [6, 8],
      [6, 9],
      [7, 9],
      [0],
      [1],
      [2],
      [3],
      [4],
      [5],
      [6],
      [7],
      [8],
      [9],
      []]
  | 2 => [
      [0, 3, 5, 7],
      [0, 3, 5, 8],
      [1, 3, 5, 7],
      [1, 3, 5, 8],
      [1, 3, 6, 8],
      [1, 3, 6, 9],
      [1, 3, 7, 9],
      [1, 4, 5, 7],
      [1, 4, 5, 8],
      [1, 4, 6, 8],
      [1, 4, 6, 9],
      [1, 4, 7, 9],
      [2, 4, 6, 8],
      [2, 4, 6, 9],
      [2, 4, 7, 9],
      [0, 2, 7],
      [0, 2, 8],
      [0, 3, 5],
      [0, 3, 7],
      [0, 3, 8],
      [0, 5, 7],
      [0, 5, 8],
      [1, 3, 5],
      [1, 3, 6],
      [1, 3, 7],
      [1, 3, 8],
      [1, 3, 9],
      [1, 4, 5],
      [1, 4, 6],
      [1, 4, 7],
      [1, 4, 8],
      [1, 4, 9],
      [1, 5, 7],
      [1, 5, 8],
      [1, 6, 8],
      [1, 6, 9],
      [1, 7, 9],
      [2, 4, 6],
      [2, 4, 7],
      [2, 4, 8],
      [2, 4, 9],
      [2, 6, 8],
      [2, 6, 9],
      [2, 7, 9],
      [3, 5, 7],
      [3, 5, 8],
      [3, 6, 8],
      [3, 6, 9],
      [3, 7, 9],
      [4, 5, 7],
      [4, 5, 8],
      [4, 6, 8],
      [4, 6, 9],
      [4, 7, 9],
      [0, 2],
      [0, 3],
      [0, 5],
      [0, 7],
      [0, 8],
      [1, 3],
      [1, 4],
      [1, 5],
      [1, 6],
      [1, 7],
      [1, 8],
      [1, 9],
      [2, 4],
      [2, 6],
      [2, 7],
      [2, 8],
      [2, 9],
      [3, 5],
      [3, 6],
      [3, 7],
      [3, 8],
      [3, 9],
      [4, 5],
      [4, 6],
      [4, 7],
      [4, 8],
      [4, 9],
      [5, 7],
      [5, 8],
      [6, 8],
      [6, 9],
      [7, 9],
      [0],
      [1],
      [2],
      [3],
      [4],
      [5],
      [6],
      [7],
      [8],
      [9],
      []]
  | 3 => [
      [0, 2, 5, 8],
      [0, 3, 5, 7],
      [0, 3, 5, 8],
      [1, 3, 5, 7],
      [1, 3, 5, 8],
      [1, 3, 6, 8],
      [1, 3, 6, 9],
      [1, 3, 7, 9],
      [1, 4, 5, 7],
      [1, 4, 5, 8],
      [1, 4, 6, 8],
      [1, 4, 6, 9],
      [1, 4, 7, 9],
      [2, 4, 5, 8],
      [2, 4, 6, 8],
      [2, 4, 6, 9],
      [0, 2, 5],
      [0, 2, 8],
      [0, 3, 5],
      [0, 3, 7],
      [0, 3, 8],
      [0, 5, 7],
      [0, 5, 8],
      [1, 3, 5],
      [1, 3, 6],
      [1, 3, 7],
      [1, 3, 8],
      [1, 3, 9],
      [1, 4, 5],
      [1, 4, 6],
      [1, 4, 7],
      [1, 4, 8],
      [1, 4, 9],
      [1, 5, 7],
      [1, 5, 8],
      [1, 6, 8],
      [1, 6, 9],
      [1, 7, 9],
      [2, 4, 5],
      [2, 4, 6],
      [2, 4, 8],
      [2, 4, 9],
      [2, 5, 8],
      [2, 6, 8],
      [2, 6, 9],
      [3, 5, 7],
      [3, 5, 8],
      [3, 6, 8],
      [3, 6, 9],
      [3, 7, 9],
      [4, 5, 7],
      [4, 5, 8],
      [4, 6, 8],
      [4, 6, 9],
      [4, 7, 9],
      [0, 2],
      [0, 3],
      [0, 5],
      [0, 7],
      [0, 8],
      [1, 3],
      [1, 4],
      [1, 5],
      [1, 6],
      [1, 7],
      [1, 8],
      [1, 9],
      [2, 4],
      [2, 5],
      [2, 6],
      [2, 8],
      [2, 9],
      [3, 5],
      [3, 6],
      [3, 7],
      [3, 8],
      [3, 9],
      [4, 5],
      [4, 6],
      [4, 7],
      [4, 8],
      [4, 9],
      [5, 7],
      [5, 8],
      [6, 8],
      [6, 9],
      [7, 9],
      [0],
      [1],
      [2],
      [3],
      [4],
      [5],
      [6],
      [7],
      [8],
      [9],
      []]

def signatures (mode : Fin 4) : List (Signature 10) := stableRows mode

private theorem covers (mode : Fin 4) :
    ((List.finRange 10).sublists.filter (stableSig mode)).all (fun w=>(signatures mode).contains w)=true := by
  fin_cases mode <;> decide +kernel

private theorem admitted_signature (mode : Fin 4) (w : Signature 10)
    (underlying : w∈(List.finRange 10).sublists) (stable : stableSig mode w=true) :
    w∈signatures mode :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (covers mode) w (List.mem_filter.mpr ⟨underlying,stable⟩))

private def allowed (mode : Fin 4) (d : Nat) (a b : Fin 10) : Bool :=
  !(decide (d=1 ∧ a=b)) && (if d≤11 then (route mode (11-d) a b).isEmpty else true)

private def banTable (mode : Fin 4) : Array Nat :=
  C13Order49ThreeEdgeWindowData.bans[mode.val]?.getD #[]

private def ban (mode : Fin 4) (d : Nat) (a : Fin 10) : Nat := (banTable mode)[10*d+a.val]?.getD 0

private theorem ban_test : ∀ mode : Fin 4,∀ d : Fin 12,∀ a b : Fin 10,
    (ban mode d.val a).testBit b.val = !(allowed mode d.val a b) := by
  intro mode d
  fin_cases mode <;> fin_cases d <;> decide +kernel

private theorem ban_correct (mode : Fin 4) (d : Nat) (a b : Fin 10) :
    (ban mode d a).testBit b.val=!(allowed mode d a b) := by
  by_cases fit : d≤11
  · exact ban_test mode ⟨d,by omega⟩ a b
  have outside : ¬(10*d+a.val<(banTable mode).size) := by
    have size := (by decide +kernel : ∀ k : Fin 4,(banTable k).size=120) mode
    omega
  unfold ban allowed
  rw [Array.getElem?_eq_none (by omega)]
  simp [fit,show d≠1 by omega]

private def marks : Signature 10→Nat
  | [] => 0
  | a::rest => (2^a.val) ||| marks rest

private def bans (mode : Fin 4) (d : Nat) : Signature 10→Nat
  | [] => 0
  | a::rest => ban mode d a ||| bans mode d rest

def compatible (mode : Fin 4) (d : Nat) (A B : Signature 10) : Bool :=
  (bans mode d A &&& marks B)==0

private theorem marked (B : Signature 10) (i : Nat) :
    (marks B).testBit i=true ↔ ∃ b∈B,b.val=i := by
  induction B with
  | nil => simp [marks]
  | cons b rest ih =>
    simp only [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (h|h)
      · exact ⟨b,Or.inl rfl,h⟩
      obtain ⟨z,hz,e⟩ := h
      exact ⟨z,Or.inr hz,e⟩
    rintro ⟨z,hz,e⟩
    rcases hz with rfl|hz
    · exact Or.inl e
    exact Or.inr ⟨z,hz,e⟩

private theorem banned (mode : Fin 4) (d : Nat) (A : Signature 10) (b : Fin 10) :
    (bans mode d A).testBit b.val=true ↔ ∃ a∈A,allowed mode d a b=false := by
  induction A with
  | nil => simp [bans]
  | cons a rest ih =>
    simp only [bans,Nat.testBit_or,Bool.or_eq_true_iff,ban_correct,Bool.not_eq_true',ih,List.mem_cons]
    constructor
    · rintro (h|h)
      · exact ⟨a,Or.inl rfl,h⟩
      obtain ⟨z,hz,e⟩ := h
      exact ⟨z,Or.inr hz,e⟩
    rintro ⟨z,hz,e⟩
    rcases hz with rfl|hz
    · exact Or.inl e
    exact Or.inr ⟨z,hz,e⟩

private theorem compatible_from (mode : Fin 4) (d : Nat) (A B : Signature 10)
    (h : ∀ a∈A,∀ b∈B,allowed mode d a b=true) : compatible mode d A B=true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  simp only [Nat.zero_testBit]
  apply Bool.eq_false_of_ne_true
  intro clash
  obtain ⟨blocked,hit⟩ := Bool.and_eq_true_iff.mp clash
  obtain ⟨b,hb,rfl⟩ := (marked B i).mp hit
  obtain ⟨a,ha,none⟩ := (banned mode d A b).mp blocked
  rw [h a ha b hb] at none
  contradiction

def rows (mode : Fin 4) (L : List Nat) : Domains 10 := L.map (fun i=>(i,signatures mode))

theorem sound {n m q : Nat} (mode : Fin 4) (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},(core mode).Adj a b → (relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q)
    (L : List Nat) (fits : ∀ i∈L,i<q) (ordered : L.Pairwise (·<·))
    (offset : Nat) (base : ∀ i∈L,offset ≤ i)
    (label : Nat→Signature 10)
    (real : ∀ i,∀ h : i∈L,label i=(List.finRange 10).filter
      (fun a=>active mode a && G.adj (F (walk.vertex ⟨i,fits i h⟩)) (A a))) :
    C13Order49WindowSearch.admitted (compatible mode) (rows mode (L.map (·-offset))) (L.map label) := by
  rw [show rows mode (L.map (·-offset))=L.map (fun i=>(i-offset,signatures mode)) by
    simp [rows,List.map_map,Function.comp_def]]
  have orderRows : (L.map (fun i=>(i-offset,signatures mode))).Pairwise (fun a b=>a.1<b.1) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ordered
    intro a b ha hb before
    exact Nat.sub_lt_sub_right (base a ha) before
  have here (i : Nat) (hi : i∈L) (a : Fin 10) (inLabel : a∈label i) :
      a∈contacts G A (F (walk.vertex ⟨i,fits i hi⟩)) := by
    rw [real i hi] at inLabel
    exact (contact_iff G A _ _).mpr (Bool.and_eq_true_iff.mp (List.mem_filter.mp inLabel).2).2
  have accept := C13Order49WindowSearch.admits_labels (compatible mode) (fun i=>label (offset+i))
    (L.map (fun i=>(i-offset,signatures mode))) orderRows
  have mapExact : ((L.map (fun i=>(i-offset,signatures mode))).map
      (fun a=>label (offset+a.1)))=L.map label := by
    rw [List.map_map]
    exact List.map_congr_left (fun i hi=>congrArg label (Nat.add_sub_of_le (base i hi)))
  rw [mapExact] at accept
  apply accept
  · intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    change label (offset+(i-offset)) ∈ signatures mode
    rw [Nat.add_sub_of_le (base i hi)]
    apply admitted_signature
    · rw [real i hi]
      exact List.mem_sublists.mpr List.filter_sublist
    apply List.all_eq_true.mpr
    intro a ha
    have live : active mode a=true := by
      have h := ha
      rw [real i hi] at h
      exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1
    simp only [live,Bool.true_and]
    apply List.all_eq_true.mpr
    intro b hb
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_ne_true
    exact C13Order49AnchorWindows.independent G (core mode) A F separate @embed short (walk.vertex ⟨i,fits i hi⟩)
      (here i hi a ha) (here i hi b hb)
  intro first hf second hs before
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  change i-offset<j-offset at before
  have ij : i<j := by have := base i hi; have := base j hj; omega
  change compatible mode (j-offset-(i-offset)) (label (offset+(i-offset))) (label (offset+(j-offset)))=true
  have span : j-offset-(i-offset)=j-i := by
    have hi := base i hi
    have hj := base j hj
    omega
  rw [span,Nat.add_sub_of_le (base i hi),Nat.add_sub_of_le (base j hj)]
  apply compatible_from
  intro a ha b hb
  unfold allowed
  have jEq : i+(j-i)=j := Nat.add_sub_of_le (Nat.le_of_lt ij)
  have copy : i+(j-i)<q := by rw [jEq]; exact fits j hj
  have ha' := here i hi a ha
  have hb' := here j hj b hb
  have hb'' : b∈contacts G A (F (walk.vertex ⟨i+(j-i),copy⟩)) := by rw [show (⟨i+(j-i),copy⟩ : Fin q)=⟨j,fits j hj⟩ from Fin.ext jEq];exact hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [Bool.not_eq_true']
    apply Bool.eq_false_of_ne_true
    intro both
    obtain ⟨one,same⟩ := of_decide_eq_true both
    have loc : i+1=j := by omega
    have fit : i+1<q := by rw [loc];exact fits j hj
    have replace : (⟨i+1,fit⟩ : Fin q)=⟨j,fits j hj⟩ := Fin.ext loc
    exact C13Order49AnchorWindows.no_common_at_one G A F separate walk i fit short a
      ⟨ha',by rw [replace,same];exact hb'⟩
  by_cases localFit : j-i≤11
  · rw [ite_eq_left localFit]
    by_contra! present
    have witnesses := realise mode (11-(j-i)) a b (by omega) (Bool.eq_false_of_ne_true present)
    exact C13Order49AnchorWindows.conflict G (core mode) A F separate @embed walk i (j-i) copy
      (by omega) avoid ha' hb'' witnesses
  rw [ite_eq_right localFit]

def cap (_mode : Fin 4) : Nat := 4

def schedule (mode : Fin 4) (q : Nat) : List (List Nat × Nat) :=
  (C13Order49ThreeEdgeWindowData.schedules[mode.val]?.getD #[])[if q=26 then 0 else 1]?.getD []

def credit (mode : Fin 4) (q : Nat) : Nat := ((schedule mode q).map Prod.snd).sum

def check (mode : Fin 4) (q : Nat) : Bool :=
  let pack := schedule mode q
  decide ((pack.flatMap Prod.fst).Nodup) &&
  pack.all (fun w =>
    decide ((∀ x∈w.1,x<q) ∧ w.1.Pairwise (·<·) ∧ w.2≤cap mode*w.1.length) &&
    !(C13Order49WindowSearch.search (compatible mode)
      (rows mode (w.1.map (·-w.1.headD 0))) (cap mode*w.1.length-w.2+1)))


structure Certificate (mode : Fin 4) (q : Nat) : Prop where
  distinct : ((schedule mode q).flatMap Prod.fst).Nodup
  legal : ∀ w∈schedule mode q, (∀ i∈w.1,i<q) ∧ w.1.Pairwise (·<·) ∧ w.2≤cap mode*w.1.length
  paid : ∀ w∈schedule mode q, ∀ labels,
    C13Order49WindowSearch.admitted (compatible mode) (rows mode (w.1.map (·-w.1.headD 0))) labels →
    (labels.map List.length).sum≤cap mode*w.1.length-w.2

theorem certificate_of_check (mode : Fin 4) (q : Nat) (checked : check mode q=true) :
    Certificate mode q := by
  obtain ⟨once,verified⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨of_decide_eq_true once,?_,?_⟩
  · intro w hw
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified w hw)).1
  intro w hw labels permit
  have excluded := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified w hw)).2
  exact C13Order49WindowSearch.bound (compatible mode) _ _ permit _ excluded

theorem pays {n m q : Nat} (mode : Fin 4) (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},(core mode).Adj a b → (relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q)
    (checked : Certificate mode q)
    (bill : ∀ x : Fin m, ((List.finRange 10).filter
      (fun a => active mode a && G.adj (F x) (A a))).length ≤ cap mode) :
    credit mode q + (∑ x : Fin m, ((List.finRange 10).filter
      (fun a => active mode a && G.adj (F x) (A a))).length) ≤ cap mode*m := by
  classical
  let charge (x : Fin m) := ((List.finRange 10).filter
    (fun a => active mode a && G.adj (F x) (A a))).length
  let loss (x : Fin m) := cap mode-charge x
  let index (i : Nat) := walk.vertex ⟨i%q,Nat.mod_lt _ positive⟩
  let pack := schedule mode q
  let occupied := pack.flatMap Prod.fst
  have distinct : occupied.Nodup := checked.distinct
  have small (i : Nat) (hi : i∈occupied) : i<q := by
    obtain ⟨w,hw,hi⟩ := List.mem_flatMap.mp hi
    exact (checked.legal w hw).1 i hi
  have different : (occupied.map index).Nodup := List.Nodup.map_on (fun i hi j hj eq => by
    have same := congrArg Fin.val (walk.injective eq)
    change i%q=j%q at same
    rwa [Nat.mod_eq_of_lt (small i hi),Nat.mod_eq_of_lt (small j hj)] at same) distinct
  have debit (w : List Nat × Nat) (hw : w∈pack) : w.2≤(w.1.map (loss ∘ index)).sum := by
    obtain ⟨fit,order,saving⟩ := checked.legal w hw
    let label (i : Nat) := (List.finRange 10).filter (fun a => active mode a && G.adj (F (index i)) (A a))
    have eq (i : Nat) (hi : i∈w.1) : index i=walk.vertex ⟨i,fit i hi⟩ :=
      congrArg walk.vertex (Fin.ext (Nat.mod_eq_of_lt (fit i hi)))
    have base (i : Nat) (hi : i∈w.1) : w.1.headD 0 ≤ i := by
      cases hs : w.1 with
      | nil => simp [hs] at hi
      | cons first rest =>
        rw [hs] at hi order
        simp only [List.headD_cons]
        rcases List.mem_cons.mp hi with rfl|ht
        · exact le_rfl
        exact ((List.pairwise_cons.mp order).1 i ht).le
    have permit := sound mode G A F separate @embed short avoid walk w.1 fit order (w.1.headD 0)
      base label (fun i hi=>by simp only [label,eq i hi])
    have upper := checked.paid w hw _ permit
    have count : ((w.1.map (loss ∘ index)).sum)+((w.1.map (charge ∘ index)).sum) =
        cap mode*w.1.length := by
      induction w.1 with
      | nil => simp
      | cons i tail ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Function.comp_apply,Nat.mul_succ]
        have point : loss (index i)+charge (index i)=cap mode := Nat.sub_add_cancel (bill _)
        omega
    change ((w.1.map label).map List.length).sum≤_ at upper
    rw [List.map_map] at upper
    change (w.1.map (charge ∘ index)).sum≤_ at upper
    omega
  have covered : credit mode q≤((occupied.map index).map loss).sum := by
    change (pack.map Prod.snd).sum≤((pack.flatMap Prod.fst).map index |>.map loss).sum
    rw [List.map_map]
    have add (p : List (List Nat × Nat)) (each : ∀ w∈p,w.2≤(w.1.map (loss ∘ index)).sum) :
        (p.map Prod.snd).sum≤((p.flatMap Prod.fst).map (loss ∘ index)).sum := by
      induction p with
      | nil => simp
      | cons w rest ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
        exact Nat.add_le_add (each w (List.mem_cons_self ..))
          (ih (fun v hv => each v (List.mem_cons_of_mem _ hv)))
    exact add pack debit
  rw [←List.sum_toFinset _ different] at covered
  have total := covered.trans (Finset.sum_le_sum_of_subset (f:=loss)
    (Finset.subset_univ (occupied.map index).toFinset))
  have exact : (∑ x : Fin m,loss x)+(∑ x : Fin m,charge x)=cap mode*m := by
    rw [←Finset.sum_add_distrib]
    simp_rw [(show ∀ x : Fin m,loss x+charge x=cap mode from fun x=>Nat.sub_add_cancel (bill x))]
    simp [Nat.mul_comm]
  change credit mode q+(∑ x : Fin m,charge x)≤_
  omega

#print axioms pays

end Erdos556External.C13Order49ThreeEdgeWindows
