module
import all C13Order49WindowSearch

/-! Christian Hissibini, private. Reflected attachment restrictions for
two pentagons joined by one edge, with fixed windows on a 26-vertex path. -/
namespace Erdos556External.C13Order49SingleCutWindows

open RamseyC12 C13ShortestOddRim
open C12ShortCircumference (relation)
open Erdos556.OddWindows (Path)
open C13Order49AnchorWindows (contacts contact_iff)
open C13Order49WindowSearch (Signature Domains)

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def oneEdge (a b : Fin 10) : Bool :=
  decide ((a.val/5=b.val/5 ∧ ((a.val+1)%5=b.val%5 ∨ (b.val+1)%5=a.val%5)) ∨
    (a=0 ∧ b=5) ∨ (a=5 ∧ b=0))

def core : RamseyC9.Graph 10 where
  Adj a b := oneEdge a b=true
  symmetric := by
    intro a b edge
    exact (by decide +kernel : ∀ a b : Fin 10,oneEdge a b=true → oneEdge b a=true) a b edge
  loopless a := (by decide +kernel : ∀ a : Fin 10,oneEdge a a≠true) a

private abbrev RouteTable := Array (List (Fin 10))
private def l0 : RouteTable := #[
  [0], [], [], [], [], [], [], [], [], [],
  [], [1], [], [], [], [], [], [], [], [],
  [], [], [2], [], [], [], [], [], [], [],
  [], [], [], [3], [], [], [], [], [], [],
  [], [], [], [], [4], [], [], [], [], [],
  [], [], [], [], [], [5], [], [], [], [],
  [], [], [], [], [], [], [6], [], [], [],
  [], [], [], [], [], [], [], [7], [], [],
  [], [], [], [], [], [], [], [], [8], [],
  [], [], [], [], [], [], [], [], [], [9]
]
private def l1 : RouteTable := #[
  [], [0,1], [], [], [0,4], [0,5], [], [], [], [],
  [1,0], [], [1,2], [], [], [], [], [], [], [],
  [], [2,1], [], [2,3], [], [], [], [], [], [],
  [], [], [3,2], [], [3,4], [], [], [], [], [],
  [4,0], [], [], [4,3], [], [], [], [], [], [],
  [5,0], [], [], [], [], [], [5,6], [], [], [5,9],
  [], [], [], [], [], [6,5], [], [6,7], [], [],
  [], [], [], [], [], [], [7,6], [], [7,8], [],
  [], [], [], [], [], [], [], [8,7], [], [8,9],
  [], [], [], [], [], [9,5], [], [], [9,8], []
]
private def l2 : RouteTable := #[
  [], [], [0,1,2], [0,4,3], [], [], [0,5,6], [], [], [0,5,9],
  [], [], [], [1,2,3], [1,0,4], [1,0,5], [], [], [], [],
  [2,1,0], [], [], [], [2,3,4], [], [], [], [], [],
  [3,4,0], [3,2,1], [], [], [], [], [], [], [], [],
  [], [4,0,1], [4,3,2], [], [], [4,0,5], [], [], [], [],
  [], [5,0,1], [], [], [5,0,4], [], [], [5,6,7], [5,9,8], [],
  [6,5,0], [], [], [], [], [], [], [], [6,7,8], [6,5,9],
  [], [], [], [], [], [7,6,5], [], [], [], [7,8,9],
  [], [], [], [], [], [8,9,5], [8,7,6], [], [], [],
  [9,5,0], [], [], [], [], [], [9,5,6], [9,8,7], [], []
]
private def l3 : RouteTable := #[
  [], [], [0,4,3,2], [0,1,2,3], [], [], [], [0,5,6,7], [0,5,9,8], [],
  [], [], [], [1,0,4,3], [1,2,3,4], [], [1,0,5,6], [], [], [1,0,5,9],
  [2,3,4,0], [], [], [], [2,1,0,4], [2,1,0,5], [], [], [], [],
  [3,2,1,0], [3,4,0,1], [], [], [], [3,4,0,5], [], [], [], [],
  [], [4,3,2,1], [4,0,1,2], [], [], [], [4,0,5,6], [], [], [4,0,5,9],
  [], [], [5,0,1,2], [5,0,4,3], [], [], [], [5,9,8,7], [5,6,7,8], [],
  [], [6,5,0,1], [], [], [6,5,0,4], [], [], [], [6,5,9,8], [6,7,8,9],
  [7,6,5,0], [], [], [], [], [7,8,9,5], [], [], [], [7,6,5,9],
  [8,9,5,0], [], [], [], [], [8,7,6,5], [8,9,5,6], [], [], [],
  [], [9,5,0,1], [], [], [9,5,0,4], [], [9,8,7,6], [9,5,6,7], [], []
]
private def l4 : RouteTable := #[
  [], [0,4,3,2,1], [], [], [0,1,2,3,4], [], [], [0,5,9,8,7], [0,5,6,7,8], [],
  [1,2,3,4,0], [], [1,0,4,3,2], [], [], [], [], [1,0,5,6,7], [1,0,5,9,8], [],
  [], [2,3,4,0,1], [], [2,1,0,4,3], [], [2,3,4,0,5], [2,1,0,5,6], [], [], [2,1,0,5,9],
  [], [], [3,4,0,1,2], [], [3,2,1,0,4], [3,2,1,0,5], [3,4,0,5,6], [], [], [3,4,0,5,9],
  [4,3,2,1,0], [], [], [4,0,1,2,3], [], [], [], [4,0,5,6,7], [4,0,5,9,8], [],
  [], [], [5,0,4,3,2], [5,0,1,2,3], [], [], [5,9,8,7,6], [], [], [5,6,7,8,9],
  [], [], [6,5,0,1,2], [6,5,0,4,3], [], [6,7,8,9,5], [], [6,5,9,8,7], [], [],
  [7,8,9,5,0], [7,6,5,0,1], [], [], [7,6,5,0,4], [], [7,8,9,5,6], [], [7,6,5,9,8], [],
  [8,7,6,5,0], [8,9,5,0,1], [], [], [8,9,5,0,4], [], [], [8,9,5,6,7], [], [8,7,6,5,9],
  [], [], [9,5,0,1,2], [9,5,0,4,3], [], [9,8,7,6,5], [], [], [9,5,6,7,8], []
]
private def l5 : RouteTable := #[
  [], [], [], [], [], [], [0,5,9,8,7,6], [], [], [0,5,6,7,8,9],
  [], [], [], [], [], [1,2,3,4,0,5], [], [1,0,5,9,8,7], [1,0,5,6,7,8], [],
  [], [], [], [], [], [], [2,3,4,0,5,6], [2,1,0,5,6,7], [2,1,0,5,9,8], [2,3,4,0,5,9],
  [], [], [], [], [], [], [3,2,1,0,5,6], [3,4,0,5,6,7], [3,4,0,5,9,8], [3,2,1,0,5,9],
  [], [], [], [], [], [4,3,2,1,0,5], [], [4,0,5,9,8,7], [4,0,5,6,7,8], [],
  [], [5,0,4,3,2,1], [], [], [5,0,1,2,3,4], [], [], [], [], [],
  [6,7,8,9,5,0], [], [6,5,0,4,3,2], [6,5,0,1,2,3], [], [], [], [], [], [],
  [], [7,8,9,5,0,1], [7,6,5,0,1,2], [7,6,5,0,4,3], [7,8,9,5,0,4], [], [], [], [], [],
  [], [8,7,6,5,0,1], [8,9,5,0,1,2], [8,9,5,0,4,3], [8,7,6,5,0,4], [], [], [], [], [],
  [9,8,7,6,5,0], [], [9,5,0,4,3,2], [9,5,0,1,2,3], [], [], [], [], [], []
]
private def l6 : RouteTable := #[
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [1,2,3,4,0,5,6], [], [], [1,2,3,4,0,5,9],
  [], [], [], [], [], [], [], [2,3,4,0,5,6,7], [2,3,4,0,5,9,8], [],
  [], [], [], [], [], [], [], [3,4,0,5,9,8,7], [3,4,0,5,6,7,8], [],
  [], [], [], [], [], [], [4,0,5,9,8,7,6], [], [], [4,0,5,6,7,8,9],
  [], [], [], [], [], [], [], [], [], [],
  [], [6,7,8,9,5,0,1], [], [], [6,7,8,9,5,0,4], [], [], [], [], [],
  [], [], [7,8,9,5,0,1,2], [7,8,9,5,0,4,3], [], [], [], [], [], [],
  [], [], [8,9,5,0,4,3,2], [8,9,5,0,1,2,3], [], [], [], [], [], [],
  [], [9,5,0,4,3,2,1], [], [], [9,5,0,1,2,3,4], [], [], [], [], []
]
private def l7 : RouteTable := #[
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [1,2,3,4,0,5,6,7], [1,2,3,4,0,5,9,8], [],
  [], [], [], [], [], [], [2,1,0,5,9,8,7,6], [2,3,4,0,5,9,8,7], [2,3,4,0,5,6,7,8], [2,1,0,5,6,7,8,9],
  [], [], [], [], [], [], [3,4,0,5,9,8,7,6], [3,2,1,0,5,9,8,7], [3,2,1,0,5,6,7,8], [3,4,0,5,6,7,8,9],
  [], [], [], [], [], [], [], [4,3,2,1,0,5,6,7], [4,3,2,1,0,5,9,8], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [6,7,8,9,5,0,1,2], [6,7,8,9,5,0,4,3], [], [], [], [], [], [],
  [], [7,6,5,0,4,3,2,1], [7,8,9,5,0,4,3,2], [7,8,9,5,0,1,2,3], [7,6,5,0,1,2,3,4], [], [], [], [], [],
  [], [8,9,5,0,4,3,2,1], [8,7,6,5,0,4,3,2], [8,7,6,5,0,1,2,3], [8,9,5,0,1,2,3,4], [], [], [], [], [],
  [], [], [9,8,7,6,5,0,1,2], [9,8,7,6,5,0,4,3], [], [], [], [], [], []
]
private def l8 : RouteTable := #[
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [1,2,3,4,0,5,9,8,7], [1,2,3,4,0,5,6,7,8], [],
  [], [], [], [], [], [], [2,3,4,0,5,9,8,7,6], [], [], [2,3,4,0,5,6,7,8,9],
  [], [], [], [], [], [], [3,2,1,0,5,9,8,7,6], [], [], [3,2,1,0,5,6,7,8,9],
  [], [], [], [], [], [], [], [4,3,2,1,0,5,9,8,7], [4,3,2,1,0,5,6,7,8], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [6,7,8,9,5,0,4,3,2], [6,7,8,9,5,0,1,2,3], [], [], [], [], [], [],
  [], [7,8,9,5,0,4,3,2,1], [], [], [7,8,9,5,0,1,2,3,4], [], [], [], [], [],
  [], [8,7,6,5,0,4,3,2,1], [], [], [8,7,6,5,0,1,2,3,4], [], [], [], [], [],
  [], [], [9,8,7,6,5,0,4,3,2], [9,8,7,6,5,0,1,2,3], [], [], [], [], [], []
]
private def l9 : RouteTable := #[
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [1,2,3,4,0,5,9,8,7,6], [], [], [1,2,3,4,0,5,6,7,8,9],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [4,3,2,1,0,5,9,8,7,6], [], [], [4,3,2,1,0,5,6,7,8,9],
  [], [], [], [], [], [], [], [], [], [],
  [], [6,7,8,9,5,0,4,3,2,1], [], [], [6,7,8,9,5,0,1,2,3,4], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [9,8,7,6,5,0,4,3,2,1], [], [], [9,8,7,6,5,0,1,2,3,4], [], [], [], [], []
]
private def l10 : RouteTable := #[
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], []
]
private def routes : Array RouteTable := #[l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10]
private def route (l : Nat) (a b : Fin 10) : Signature 10 :=
  (routes[l]?.getD #[])[10*a.val+b.val]?.getD []

private def Valid (l : Nat) (a b : Fin 10) (w : Signature 10) : Prop :=
  w.length=l+1 ∧ w.Nodup ∧ w.getD 0 a=a ∧ w.getD l a=b ∧
    ∀ i : Fin l,oneEdge (w.getD i.val a) (w.getD (i.val+1) a)=true

private instance (l : Nat) (a b : Fin 10) (w : Signature 10) : Decidable (Valid l a b w) := by
  unfold Valid
  infer_instance

private theorem route_valid : ∀ l : Fin 11,∀ a b : Fin 10,
    (route l.val a b).isEmpty=false→Valid l.val a b (route l.val a b) := by decide +kernel

private theorem realise (l : Nat) (a b : Fin 10) (small : l≤10)
    (present : (route l a b).isEmpty=false) : Nonempty (core.SimplePath l a b) := by
  let w := route l a b
  obtain ⟨len,distinct,first,last,edges⟩ := route_valid ⟨l,by omega⟩ a b present
  change w.length=l+1 at len
  change w.Nodup at distinct
  let f (i : Fin (l+1)) := w.getD i.val a
  refine ⟨⟨f,?_,first,last,edges⟩⟩
  intro i j same
  have hi : i.val<w.length := by rw [len]; exact i.isLt
  have hj : j.val<w.length := by rw [len]; exact j.isLt
  exact Fin.ext ((distinct.getD_inj hi hj).mp same)

private def stableSig (w : Signature 10) : Bool :=
  w.all (fun a=>w.all (fun b=> !(oneEdge a b)))

private def signatures : List (Signature 10) := (List.finRange 10).sublists.filter stableSig

private def allowed (d : Nat) (a b : Fin 10) : Bool :=
  !(decide (d=1 ∧ a=b)) && (if d≤11 then (route (11-d) a b).isEmpty else true)

private def banTable : Array Nat := #[
  0,0,0,0,0,0,0,0,0,0,
  1,2,4,8,16,32,64,128,256,512,
  0,576,0,0,576,0,18,0,0,18,
  0,384,576,576,384,0,12,18,18,12,
  0,384,960,960,384,0,12,30,30,12,
  0,576,384,384,576,0,18,12,12,18,
  576,416,960,960,416,18,13,30,30,13,
  402,389,618,628,393,588,172,339,659,300,
  396,600,49,35,582,396,786,545,97,210,
  588,56,17,3,38,402,769,544,96,193,
  50,5,10,20,9,577,160,320,640,288,
  1,2,4,8,16,32,64,128,256,512
]
private def ban (d : Nat) (a : Fin 10) : Nat := banTable[10*d+a.val]?.getD 0

private theorem ban_test : ∀ d : Fin 12,∀ a b : Fin 10,
    (ban d.val a).testBit b.val = !(allowed d.val a b) := by decide +kernel

private theorem ban_correct (d : Nat) (a b : Fin 10) :
    (ban d a).testBit b.val=!(allowed d a b) := by
  by_cases fit : d≤11
  · exact ban_test ⟨d,by omega⟩ a b
  have outside : ¬(10*d+a.val<banTable.size) := by
    have size : banTable.size=120 := by decide +kernel
    omega
  unfold ban allowed
  rw [Array.getElem?_eq_none (by omega)]
  simp [fit,show d≠1 by omega]

private def marks : Signature 10→Nat
  | [] => 0
  | a::rest => (2^a.val) ||| marks rest

private def bans (d : Nat) : Signature 10→Nat
  | [] => 0
  | a::rest => ban d a ||| bans d rest

private def compatible (d : Nat) (A B : Signature 10) : Bool :=
  (bans d A &&& marks B)==0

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

private theorem banned (d : Nat) (A : Signature 10) (b : Fin 10) :
    (bans d A).testBit b.val=true ↔ ∃ a∈A,allowed d a b=false := by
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

private theorem compatible_from (d : Nat) (A B : Signature 10)
    (h : ∀ a∈A,∀ b∈B,allowed d a b=true) : compatible d A B=true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  simp only [Nat.zero_testBit]
  apply Bool.eq_false_of_ne_true
  intro clash
  obtain ⟨blocked,hit⟩ := Bool.and_eq_true_iff.mp clash
  obtain ⟨b,hb,rfl⟩ := (marked B i).mp hit
  obtain ⟨a,ha,none⟩ := (banned d A b).mp blocked
  rw [h a ha b hb] at none
  contradiction

private def rows (L : List Nat) : Domains 10 := L.map (fun i=>(i,signatures))

private theorem sound {n m q : Nat} (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},core.Adj a b → (relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q)
    (L : List Nat) (fits : ∀ i∈L,i<q) (ordered : L.Pairwise (·<·))
    (label : Nat→Signature 10)
    (real : ∀ i,∀ h : i∈L,label i=(List.finRange 10).filter
      (fun a=>G.adj (F (walk.vertex ⟨i,fits i h⟩)) (A a))) :
    C13Order49WindowSearch.admitted compatible (rows L) (L.map label) := by
  have orderRows : (rows L).Pairwise (fun a b=>a.1<b.1) := by
    simpa [rows,List.pairwise_map,Function.comp_def] using ordered
  have here (i : Nat) (hi : i∈L) (a : Fin 10) (inLabel : a∈label i) :
      a∈contacts G A (F (walk.vertex ⟨i,fits i hi⟩)) := by
    rw [real i hi] at inLabel
    exact (contact_iff G A _ _).mpr (List.mem_filter.mp inLabel).2
  have accept := C13Order49WindowSearch.admits_labels compatible label (rows L) orderRows
  have mapExact : (rows L).map (fun a=>label a.1)=L.map label := by simp [rows,List.map_map,Function.comp_def]
  rw [mapExact] at accept
  apply accept
  · intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · rw [real i hi]
      exact List.mem_sublists.mpr List.filter_sublist
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_ne_true
    exact C13Order49AnchorWindows.independent G core A F separate @embed short (walk.vertex ⟨i,fits i hi⟩)
      (here i hi a ha) (here i hi b hb)
  intro first hf second hs before
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  change i<j at before
  apply compatible_from
  intro a ha b hb
  unfold allowed
  have jEq : i+(j-i)=j := Nat.add_sub_of_le (Nat.le_of_lt before)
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
    have witnesses := realise (11-(j-i)) a b (by omega) (Bool.eq_false_of_ne_true present)
    exact C13Order49AnchorWindows.conflict G core A F separate @embed walk i (j-i) copy
      (by omega) avoid ha' hb'' witnesses
  rw [ite_eq_right localFit]

private def pack : List (List Nat×Nat) :=
  [([0,1,8,9],10),([0,1,9],8),([0,8,9],8)]

private theorem window_four :
    C13Order49WindowSearch.search compatible (rows [0,1,8,9]) 11=false := by decide +kernel

private theorem window_left :
    C13Order49WindowSearch.search compatible (rows [0,1,9]) 9=false := by decide +kernel

private theorem window_right :
    C13Order49WindowSearch.search compatible (rows [0,8,9]) 9=false := by decide +kernel

private theorem checked :
    pack.all (fun w=> !(C13Order49WindowSearch.search compatible (rows w.1) (w.2+1)))=true := by
  simp [pack,window_four,window_left,window_right]

theorem attachment_windows {n m : Nat} (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},core.Adj a b → (relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 10)
    (L : List Nat) (cap : Nat) (here : (L,cap)∈pack) :
    let labels (i : Nat) := (List.finRange 10).filter
      (fun a=>G.adj (F (walk.vertex ⟨i%10,Nat.mod_lt _ (by decide)⟩)) (A a))
    (L.map (fun i=>(labels i).length)).sum≤cap := by
  intro labels
  have allValid : pack.all (fun w=>decide ((∀ x∈w.1,x<10) ∧ w.1.Pairwise (·<·)))=true := by decide +kernel
  obtain ⟨fits,ordered⟩ := of_decide_eq_true (List.all_eq_true.mp allValid (L,cap) here)
  have exact (x : Nat) (hx : x∈L) : labels x=(List.finRange 10).filter
      (fun a=>G.adj (F (walk.vertex ⟨x,fits x hx⟩)) (A a)) := by
    have eq : (⟨x%10,Nat.mod_lt _ (by decide)⟩ : Fin 10)=⟨x,fits x hx⟩ := Fin.ext (Nat.mod_eq_of_lt (fits x hx))
    simp only [labels,eq]
  have permit := sound G A F separate @embed short avoid walk L fits ordered labels exact
  have close := List.all_eq_true.mp checked (L,cap) here
  have result := C13Order49WindowSearch.bound compatible (rows L) (L.map labels) permit cap
    ((Bool.not_eq_true' _).mp close)
  simpa only [List.map_map,Function.comp_def] using result

private def interval {m : Nat} {H : Graph m} (W : Path (relation H).Adj 26)
    (start : Nat) (fits : start+9<26) : Path (relation H).Adj 10 := by
  let pos (i : Fin 10) : Fin 26 := ⟨start+i.val,by have := i.isLt;omega⟩
  refine ⟨W.vertex ∘ pos,W.injective.comp ?_,?_⟩
  · intro i j eq
    have h := congrArg Fin.val eq
    apply Fin.ext
    change start+i.val=start+j.val at h
    omega
  intro i
  let j : Fin (26-1) := ⟨start+i.val,by have := i.isLt;omega⟩
  have h := W.step j
  change (relation H).Adj (W.vertex ⟨start+i.val,by have := i.isLt;omega⟩)
    (W.vertex ⟨start+(i.val+1),by have := i.isLt;omega⟩)
  have next : (⟨start+(i.val+1),by have := i.isLt;omega⟩ : Fin 26)=
      ⟨j.val+1,by have := j.isLt;omega⟩ := Fin.ext (by dsimp [j];omega)
  rw [next]
  exact h

theorem path_cap {n m : Nat} (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},core.Adj a b → (relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 26) :
    let f (i : Nat) := ((List.finRange 10).filter
      (fun a=>G.adj (F (walk.vertex ⟨i%26,Nat.mod_lt _ (by decide)⟩)) (A a))).length
    ((List.range 26).map f).sum≤68 := by
  intro f
  have whole (offset : Nat) (fit : offset+9<26) (P : List Nat) (maxWeight : Nat) (inPack : (P,maxWeight)∈pack) :
      (P.map (fun i=>f (offset+i))).sum≤maxWeight := by
    let shortPath := interval walk offset fit
    have packet := attachment_windows G A F separate @embed short avoid shortPath P maxWeight inPack
    have allSmall : pack.all (fun w=>decide (∀ i∈w.1,i<10))=true := by decide +kernel
    have small : ∀ i∈P,i<10 := of_decide_eq_true (List.all_eq_true.mp allSmall (P,maxWeight) inPack)
    refine le_trans ?_ packet
    apply le_of_eq
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have inside : i<10 := small i hi
    have through : offset+i<26 := by omega
    simp only [f,Nat.mod_eq_of_lt through,Nat.mod_eq_of_lt inside,shortPath,interval,Function.comp_apply]
  have first : ([0,1,8,9].map f).sum≤10 := whole 0 (by decide) [0,1,8,9] 10 (by decide +kernel)
  have second : ([2,3,11].map f).sum≤8 := whole 2 (by decide) [0,1,9] 8 (by decide +kernel)
  have third : ([4,5,13].map f).sum≤8 := whole 4 (by decide) [0,1,9] 8 (by decide +kernel)
  have fourth : ([6,7,15].map f).sum≤8 := whole 6 (by decide) [0,1,9] 8 (by decide +kernel)
  have fifth : ([10,18,19].map f).sum≤8 := whole 10 (by decide) [0,8,9] 8 (by decide +kernel)
  have sixth : ([12,20,21].map f).sum≤8 := whole 12 (by decide) [0,8,9] 8 (by decide +kernel)
  have seventh : ([14,22,23].map f).sum≤8 := whole 14 (by decide) [0,8,9] 8 (by decide +kernel)
  have eighth : ([16,17,24,25].map f).sum≤10 := whole 16 (by decide) [0,1,8,9] 10 (by decide +kernel)
  have cover : ([0,1,8,9]++[2,3,11]++[4,5,13]++[6,7,15]++[10,18,19]++[12,20,21]++
      [14,22,23]++[16,17,24,25]).Perm (List.range 26) := by decide +kernel
  have total := (cover.map f).sum_eq
  simp only [List.map_append,List.sum_append] at total
  omega

#print axioms path_cap
#print axioms attachment_windows
end Erdos556External.C13Order49SingleCutWindows
