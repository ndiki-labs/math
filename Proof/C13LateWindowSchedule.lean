module
import all C13LateSupportLedger
import Mathlib.Data.List.Nodup

/-! Christian Hissibini, private. Disjoint positional windows transfer the
actual pentagon contact losses to the scalar ledger. -/
namespace Erdos556External.C13LateWindowSchedule

open RamseyC12 C12RostaFrame C12RostaRed Erdos556.OddWindows C13ShortestOddRim
open C12ShortCircumference (relation)
open C13LateSupportLedger (support delta)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

inductive Window where
  | triple (i : Nat)
  | near (i gap : Nat)
  | far (i gap : Nat)
  deriving DecidableEq

def Window.points : Window→List Nat
  | .triple i => [i,i+4,i+8]
  | .near i gap | .far i gap => [i,i+gap]

def Window.valid (q : Nat) : Window→Prop
  | .triple i => i+8<q
  | .near i gap => (gap=4 ∨ gap=6 ∨ gap=7) ∧ i+gap<q
  | .far i gap => (gap=8 ∨ gap=9) ∧ i+gap<q

instance (q : Nat) (W : Window) : Decidable (W.valid q) := by cases W <;> unfold Window.valid <;> infer_instance

def Window.credit (t d : Nat) : Window→Nat
  | .triple _ => 2*t-d
  | .near _ _ => t-d
  | .far _ _ => t

private def byFour (q : Nat) : List Window :=
  (List.range q).filterMap fun i=>
    if i%12<4 then
      if i+8<q then some (.triple i) else if i+4<q then some (.near i 4) else none
    else none

private def byEight (q : Nat) : List Window :=
  ((List.range q).filter (fun i=>decide (i%16<8 ∧ i+8<q))).map (fun i=>.far i 8)

private def throughEighteen : List Window :=
  [.far 0 8,.far 9 8]++((List.range 7).map (fun i=>.far (i+1) 9))

private def extra : List (List Window) :=
  [[.triple 0,.triple 1,.triple 3,.far 6 9,.far 10 9,.triple 12,.triple 13,.triple 14],
   [.triple 0,.triple 1,.triple 2,.far 3 8,.far 7 9,.far 12 8,.triple 13,.triple 14,.triple 15],
   [.triple 0,.triple 1,.triple 2,.triple 3,.far 12 8,.triple 13,.triple 14,.triple 15,.far 16 8],
   [.triple 0,.triple 1,.triple 2,.triple 3,.far 12 8,.far 13 8,.triple 14,.triple 15,.far 16 8,.far 17 8],
   [.triple 0,.triple 1,.triple 2,.triple 3,.triple 12,.triple 13,.far 14 9,.far 15 9,.triple 18,.near 19 6]]

def schedules (q : Nat) : List (List Window) :=
  [byFour q,byEight q]++((if 18≤q then [throughEighteen] else [])++
    extra.filter (fun L=>L.all (fun W=>decide (W.valid q))))

def scheduleOK (q : Nat) (L : List Window) : Prop :=
  (L.flatMap Window.points).Nodup ∧ ∀ W∈L,W.valid q

instance (q : Nat) (L : List Window) : Decidable (scheduleOK q L) := by unfold scheduleOK;infer_instance

private theorem checked : ∀ q : Fin 50,(schedules q.val).all (fun L=>decide (scheduleOK q.val L))=true := by
  decide +kernel

theorem accepted (q : Nat) (small : q≤49) (L : List Window) (here : L∈schedules q) :
    scheduleOK q L :=
  of_decide_eq_true (List.all_eq_true.mp (checked ⟨q,by omega⟩) L here)

def credit (t d q : Nat) : Nat :=
  ((schedules q).map (fun L=>(L.map (Window.credit t d)).sum)).foldl max 0

private theorem max_reached (L : List Nat) (a : Nat) :
    L.foldl max a=a ∨ L.foldl max a∈L := by
  induction L generalizing a with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
    rcases ih (max a x) with eq|mem
    · rcases le_total a x with h|h
      · exact Or.inr (List.mem_cons.mpr (Or.inl (eq.trans (max_eq_right h))))
      exact Or.inl (eq.trans (max_eq_left h))
    exact Or.inr (List.mem_cons.mpr (Or.inr mem))

theorem reaches (t d q : Nat) :
    ∃ L∈schedules q,credit t d q=(L.map (Window.credit t d)).sum := by
  let f := fun L : List Window=>(L.map (Window.credit t d)).sum
  let l := (schedules q).map f
  change ∃ L∈_,l.foldl max 0=f L
  rcases max_reached l 0 with zero|member
  · have base : byFour q∈schedules q := by simp [schedules]
    have value : f (byFour q)∈l := List.mem_map.mpr ⟨_,base,rfl⟩
    have lower (s : Nat) (l : List Nat) : s≤l.foldl max s := by
      induction l generalizing s with
      | nil => rfl
      | cons x xs step => exact (Nat.le_max_left s x).trans (step _)
    have includes (l : List Nat) (s x : Nat) (h : x∈l) : x≤l.foldl max s := by
      induction l generalizing s with
      | nil => simp at h
      | cons a rest ih =>
        rcases List.mem_cons.mp h with same|mem
        · subst a
          exact (Nat.le_max_right s x).trans (lower _ _)
        exact ih _ mem
    have eq := includes l 0 (f (byFour q)) value
    exact ⟨_,base,by omega⟩
  obtain ⟨L,mem,eq⟩ := List.mem_map.mp member
  exact ⟨L,mem,eq.symm⟩

theorem pays {n t m q : Nat} (G : Graph n) (P : Fin t→Rim G 5) (F : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j : Fin t},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (path : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q) (small : q≤49) :
    credit t (delta P) q+
      (∑ x : Fin m,∑ i : Fin t,(touches (P i) (F x)).card)≤2*(m*t) := by
  classical
  let H := G.induced F F.injective
  let atVertex (s : Nat) := path.vertex ⟨s%q,Nat.mod_lt s positive⟩
  let bill (x : Fin m) := ∑ i : Fin t,(touches (P i) (F x)).card
  let loss (x : Fin m) := 2*t-bill x
  have billCap (x : Fin m) : bill x≤2*t := by
    have h := C13LateSupportLedger.contact G P F short clean x
    have count : (support P (F x)).card≤t := by simpa using Finset.card_le_card (Finset.subset_univ (support P (F x)))
    change bill x≤t+(support P (F x)).card at h
    omega
  have pathPart (i k : Nat) (fit : i+k<q) :
      Nonempty ((relation H).SimplePath k (atVertex i) (atVertex (i+k))) := by
    have h := C13LateTerminalPath.interval (G:=H) path i k fit
    have iFit : i<q := by omega
    simpa only [atVertex,Nat.mod_eq_of_lt iFit,Nat.mod_eq_of_lt fit] using h
  have debit (W : Window) (fit : W.valid q) :
      W.credit t (delta P)≤(W.points.map (loss ∘ atVertex)).sum := by
    cases W with
    | triple i =>
      change i+8<q at fit
      obtain ⟨left⟩ := pathPart i 4 (by omega)
      obtain ⟨right⟩ := pathPart (i+4) 4 (by omega)
      obtain ⟨outer⟩ := pathPart i 8 fit
      have third : i+4+4=i+8 := by omega
      rw [third] at right
      have width := C13LateSupportLedger.triple G P F short avoid @apart clean left right outer
      have c0 : bill (atVertex i)≤t+(support P (F (atVertex i))).card :=
        C13LateSupportLedger.contact G P F short clean _
      have c1 : bill (atVertex (i+4))≤t+(support P (F (atVertex (i+4)))).card :=
        C13LateSupportLedger.contact G P F short clean _
      have c2 : bill (atVertex (i+8))≤t+(support P (F (atVertex (i+8)))).card :=
        C13LateSupportLedger.contact G P F short clean _
      change 2*t-delta P≤loss (atVertex i)+(loss (atVertex (i+4))+loss (atVertex (i+8)))
      unfold loss
      omega
    | near i gap =>
      obtain ⟨length,fit⟩ := fit
      obtain ⟨walk⟩ := pathPart i gap fit
      have width := C13LateSupportLedger.close_pair G P F short avoid @apart clean walk length
      have c0 : bill (atVertex i)≤t+(support P (F (atVertex i))).card :=
        C13LateSupportLedger.contact G P F short clean _
      have c1 : bill (atVertex (i+gap))≤t+(support P (F (atVertex (i+gap)))).card :=
        C13LateSupportLedger.contact G P F short clean _
      change t-delta P≤loss (atVertex i)+loss (atVertex (i+gap))
      unfold loss
      omega
    | far i gap =>
      obtain ⟨length,fit⟩ := fit
      obtain ⟨walk⟩ := pathPart i gap fit
      have width := C13LateSupportLedger.far_pair G P F short avoid clean walk length
      have c0 : bill (atVertex i)≤t+(support P (F (atVertex i))).card :=
        C13LateSupportLedger.contact G P F short clean _
      have c1 : bill (atVertex (i+gap))≤t+(support P (F (atVertex (i+gap)))).card :=
        C13LateSupportLedger.contact G P F short clean _
      change t≤loss (atVertex i)+loss (atVertex (i+gap))
      unfold loss
      omega
  obtain ⟨L,inside,value⟩ := reaches t (delta P) q
  obtain ⟨once,legal⟩ := accepted q small L inside
  let positions := L.flatMap Window.points
  have limits (i : Nat) (hi : i∈positions) : i<q := by
    obtain ⟨W,hW,hi⟩ := List.mem_flatMap.mp hi
    have ok := legal W hW
    cases W <;> simp only [Window.points,List.mem_cons,List.mem_nil_iff,or_false] at hi <;>
      simp only [Window.valid] at ok <;> rcases hi with rfl|rfl|rfl <;> omega
  have distinct : (positions.map atVertex).Nodup :=
    List.Nodup.map_on (fun i hi j hj eq=>by
      have h := congrArg Fin.val (path.injective eq)
      change i%q=j%q at h
      rwa [Nat.mod_eq_of_lt (limits i hi),Nat.mod_eq_of_lt (limits j hj)] at h) once
  have cover : credit t (delta P) q≤((positions.map atVertex).map loss).sum := by
    rw [value,List.map_map]
    change (L.map (Window.credit t (delta P))).sum≤((L.flatMap Window.points).map (loss ∘ atVertex)).sum
    clear value inside positions once distinct limits
    induction L with
    | nil => simp
    | cons W rest ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
      exact Nat.add_le_add (debit W (legal W (List.mem_cons_self))) (ih (fun V h=>legal V (List.mem_cons_of_mem _ h)))
  rw [←List.sum_toFinset _ distinct] at cover
  have below := Finset.sum_le_sum_of_subset (f:=loss) (Finset.subset_univ ((positions.map atVertex).toFinset))
  have exact : (∑ x : Fin m,loss x)+(∑ x : Fin m,bill x)=2*(m*t) := by
    rw [←Finset.sum_add_distrib]
    have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>Nat.sub_add_cancel (billCap x))
    change (∑ x : Fin m,(loss x+bill x))=∑ x : Fin m,2*t at h
    rw [h,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_left_comm m 2 t
  change credit t (delta P) q+(∑ x : Fin m,bill x)≤_
  rw [←exact]
  exact Nat.add_le_add_right (cover.trans below) _

#print axioms accepted
#print axioms pays
end Erdos556External.C13LateWindowSchedule

