module
public meta import Lean.PrivateName
import all Odd28TriangleSixProfiles6
import all Odd29TriangleSixProfiles8
import all OddDiagonalGapBudget
import all Erdos556External.Even47DetourIncidence
import all Odd36CrossCharge
import all OddWindowChord

namespace Erdos556External.Odd27TriangleSixProfiles5
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
universe u

/-- Entries for all possible chords after excluding chords of span two. -/
private def chord (k : Fin 10) : Fin 7×Fin 7 :=
  [(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,5),(2,6),(3,6)][k.val]

private def longChord (u v : Fin 7) : Prop := u.val+3≤v.val

private theorem chord_complete (u v : Fin 7) (long : longChord u v) :
    ∃ k : Fin 10,chord k=(u,v) := by
  have table : ∀ a b : Fin 7, a.val+3≤b.val → ∃ k : Fin 10,chord k=(a,b) := by decide +kernel
  exact table u v long

private theorem chords_long (k : Fin 10) : (chord k).1.val+3≤(chord k).2.val := by
  have table : ∀ j : Fin 10,(chord j).1.val+3≤(chord j).2.val := by decide +kernel
  exact table k

private def graphs : (n : Nat)→List (Fin n→Bool)
  | 0 => [Fin.elim0]
  | n+1 => (graphs n).flatMap (fun f=>[Fin.cases false f,Fin.cases true f])

private theorem enumerate (n : Nat) (f : Fin n→Bool) : f∈graphs n := by
  induction n with
  | zero =>
    have equal : f=Fin.elim0 := funext (fun i=>Fin.elim0 i)
    simp [graphs,equal]
  | succ n ih =>
    unfold graphs
    let rest (i : Fin n) := f i.succ
    apply List.mem_flatMap.mpr
    refine ⟨rest,ih rest,?_⟩
    have first : f=Fin.cases (f 0) rest := by
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp [rest]
    rw [first]
    cases f 0 <;> simp

private def literal (i j : Fin 7) : Bool :=
  decide (i.val+1=j.val ∨ j.val+1=i.val)

def matrix (flag : Fin 10→Bool) (i j : Fin 7) : Bool :=
  literal i j || (List.finRange 10).any (fun k=>
    flag k && (decide (chord k=(i,j)) || decide (chord k=(j,i))))

private def triangles (flag : Fin 10→Bool) : Bool :=
  (List.finRange 7).any fun i=>(List.finRange 7).any fun j=>(List.finRange 7).any fun k=>
    matrix flag i j && matrix flag j k && matrix flag i k

private def count (flag : Fin 10→Bool) (i : Fin 7) : Nat :=
  ((List.finRange 7).filter (matrix flag i)).length

private def indexed (h : Fin 4) (r : Fin 4) : Fin 7 := ⟨h.val+r.val,by omega⟩

def slot (h : Fin 4) (r : Fin 4) : Fin 7 := indexed h r

private def permitting (flag : Fin 10→Bool) (i j : Fin 7) : Bool :=
  !matrix flag i j &&
  (if r : i.val<6 ∧ j.val<6 then !matrix flag ⟨i.val+1,by omega⟩ ⟨j.val+1,by omega⟩ else true) &&
  (if l : 0 < i.val then !matrix flag ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩ else true)

def score (flag : Fin 10→Bool) (h : Fin 4) : Nat :=
  count flag (slot h 0)+count flag (slot h 1)+count flag (slot h 2)+count flag (slot h 3)+
    (if permitting flag (slot h 0) (slot h 3) then 1 else 0)+
    (if permitting flag (slot h 0) (slot h 2) || permitting flag (slot h 1) (slot h 3) then 1 else 0)

def targetFlag : Nat→(Fin 10→Bool)
  | 0 => fun i=>[false,false,false,false,false,false,true,true,false,true][i.val]
  | 1 => fun i=>[false,false,false,false,true,false,true,true,false,true][i.val]
  | 2 => fun i=>[false,false,false,true,false,true,false,false,true,false][i.val]
  | 3 => fun i=>[false,false,false,true,true,false,false,true,false,true][i.val]
  | 4 => fun i=>[false,false,true,false,false,false,true,true,false,true][i.val]
  | 5 => fun i=>[false,false,true,false,true,false,false,true,false,true][i.val]
  | 6 => fun i=>[false,false,true,false,true,false,true,false,false,true][i.val]
  | 7 => fun i=>[false,false,true,false,true,false,true,true,false,false][i.val]
  | 8 => fun i=>[false,false,true,false,true,false,true,true,false,true][i.val]
  | 9 => fun i=>[false,true,false,false,false,false,false,true,false,true][i.val]
  | 10 => fun i=>[false,true,false,false,false,false,true,true,false,true][i.val]
  | 11 => fun i=>[false,true,false,false,false,true,false,false,false,true][i.val]
  | 12 => fun i=>[false,true,false,false,false,true,false,false,true,false][i.val]
  | 13 => fun i=>[false,true,false,true,false,false,false,true,false,true][i.val]
  | 14 => fun i=>[false,true,false,true,false,true,false,false,false,false][i.val]
  | 15 => fun i=>[false,true,false,true,false,true,false,false,false,true][i.val]
  | 16 => fun i=>[false,true,false,true,false,true,false,false,true,false][i.val]
  | 17 => fun i=>[true,false,false,false,false,false,false,true,false,true][i.val]
  | 18 => fun i=>[true,false,false,false,false,false,true,true,false,true][i.val]
  | 19 => fun i=>[true,false,false,false,false,true,false,false,false,true][i.val]
  | 20 => fun i=>[true,false,false,false,false,true,false,false,true,false][i.val]
  | 21 => fun i=>[true,false,false,false,true,false,false,false,false,true][i.val]
  | 22 => fun i=>[true,false,false,false,true,false,false,false,true,false][i.val]
  | 23 => fun i=>[true,false,false,false,true,false,false,true,false,true][i.val]
  | 24 => fun i=>[true,false,false,false,true,false,true,false,false,true][i.val]
  | 25 => fun i=>[true,false,false,false,true,false,true,true,false,false][i.val]
  | 26 => fun i=>[true,false,false,false,true,false,true,true,false,true][i.val]
  | 27 => fun i=>[true,false,false,true,false,true,false,false,true,false][i.val]
  | 28 => fun i=>[true,false,false,true,true,false,false,false,true,false][i.val]
  | 29 => fun i=>[true,false,false,true,true,false,false,true,false,false][i.val]
  | 30 => fun i=>[true,false,true,false,false,false,false,true,false,true][i.val]
  | 31 => fun i=>[true,false,true,false,false,false,true,false,false,true][i.val]
  | 32 => fun i=>[true,false,true,false,false,false,true,true,false,false][i.val]
  | 33 => fun i=>[true,false,true,false,false,false,true,true,false,true][i.val]
  | 34 => fun i=>[true,false,true,false,true,false,false,false,false,false][i.val]
  | 35 => fun i=>[true,false,true,false,true,false,false,false,false,true][i.val]
  | 36 => fun i=>[true,false,true,false,true,false,false,false,true,false][i.val]
  | 37 => fun i=>[true,false,true,false,true,false,false,true,false,false][i.val]
  | 38 => fun i=>[true,false,true,false,true,false,false,true,false,true][i.val]
  | 39 => fun i=>[true,false,true,false,true,false,true,false,false,false][i.val]
  | 40 => fun i=>[true,false,true,false,true,false,true,false,false,true][i.val]
  | 41 => fun i=>[true,false,true,false,true,false,true,true,false,false][i.val]
  | 42 => fun i=>[true,false,true,false,true,false,true,true,false,true][i.val]
  | 43 => fun i=>[false,true,false,true,false,false,false,false,true,false][i.val]
  | _ => fun _=>false

private def recognized (flag : Fin 10→Bool) : Bool :=
  (List.range 44).any (fun mode=>(List.finRange 10).all (fun i=>decide (flag i=targetFlag mode i)))

private def checked (flag : Fin 10→Bool) : Bool :=
  if triangles flag then true else
  if (List.finRange 4).all (fun h=>decide (12≤score flag h))
    then recognized flag else true

macro "oldTriangleShape%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd28TriangleSixProfiles6 name.getId))

private theorem verifyOne (flag : Fin 10→Bool) : checked flag=true :=
  (oldTriangleShape% Erdos556External.Odd28TriangleSixProfiles6.verifyOne) flag

private theorem adjacent {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (flag : Fin 10→Bool)
    (correct : ∀ k,flag k=true↔G.Adj (Q.vertex (chord k).1) (Q.vertex (chord k).2))
    (i j : Fin 7) : matrix flag i j=true ↔ G.Adj (Q.vertex i) (Q.vertex j) := by
  have easy (a b : Fin 7) (next : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
    let k : Fin 6 := ⟨a.val,by omega⟩
    have k1 : k.castSucc=a := Fin.ext rfl
    have k2 : k.succ=b := Fin.ext next
    have edge := Q.step k
    change G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) at edge
    rwa [k1,k2] at edge
  constructor
  · intro chosen
    unfold matrix at chosen
    rcases Bool.or_eq_true_iff.mp chosen with step|edge
    · rcases (of_decide_eq_true step : i.val+1=j.val ∨ j.val+1=i.val) with forward|back
      · exact easy i j forward
      exact (easy j i back).symm
    obtain ⟨k,_,link⟩ := List.any_eq_true.mp edge
    obtain ⟨present,orientation⟩ := Bool.and_eq_true_iff.mp link
    rcases Bool.or_eq_true_iff.mp orientation with first|second
    · have eq : chord k=(i,j) := of_decide_eq_true first
      have edge' := (correct k).mp present
      rwa [eq] at edge'
    have eq : chord k=(j,i) := of_decide_eq_true second
    have edge' := (correct k).mp present
    rw [eq] at edge'
    exact edge'.symm
  intro edge
  unfold matrix
  by_cases step : i.val+1=j.val ∨ j.val+1=i.val
  · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true step))
  have noSkip (a b : Fin 7) (gap : a.val+2=b.val) : ¬G.Adj (Q.vertex a) (Q.vertex b) := by
    let k : Fin 7 := ⟨a.val+1,by omega⟩
    exact free (Q.vertex k) _ _ (easy a k (by rfl)).symm (easy k b (by change a.val+1+1=b.val;omega))
  have apart : i.val≠j.val := fun eq=>G.irrefl (Fin.ext eq ▸ edge)
  have longer : longChord i j ∨ longChord j i := by
    unfold longChord
    by_cases ij : i.val<j.val
    · have notTwo : i.val+2≠j.val := fun eq=>noSkip i j eq edge
      omega
    have notTwo : j.val+2≠i.val := fun eq=>noSkip j i eq edge.symm
    omega
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.any_eq_true.mpr
  rcases longer with first|last
  · obtain ⟨k,eq⟩ := chord_complete i j first
    refine ⟨k,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨(correct k).mpr ?_,?_⟩⟩
    · rwa [eq]
    exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true eq))
  obtain ⟨k,eq⟩ := chord_complete j i last
  refine ⟨k,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨(correct k).mpr ?_,?_⟩⟩
  · rw [eq]
    exact edge.symm
  exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true eq))

theorem profile {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+5≤4*δ) (pathLong : 11≤p)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (none : ∀ h (fit : h+3≤6),
      ¬Nonempty (FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : ThreeSegmentFan.Exterior P Q apart)=>
          G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2)) :
    ∃ mode : Nat, mode<44 ∧
      (∀ i j : Fin 7,matrix (targetFlag mode) i j=true ↔ G.Adj (Q.vertex i) (Q.vertex j)) ∧
      ∀ (h : Fin 4) (U : Finset (ThreeSegmentFan.Exterior P Q apart)),
        (∀ z∈U,∀ r : Fin 4,¬G.Adj (Q.vertex (slot h r)) z.val.val) →
          U.card+12≤score (targetFlag mode) h := by
  classical
  let flag (k : Fin 10) := decide (G.Adj (Q.vertex (chord k).1) (Q.vertex (chord k).2))
  have adj := adjacent G Q free flag (fun _=>Iff.of_eq decide_eq_true_eq)
  have noTriangle : triangles flag=false := by
    by_contra! yes
    obtain ⟨i,_,more⟩ := List.any_eq_true.mp (show triangles flag=true from by cases h : triangles flag <;> simp_all)
    obtain ⟨j,_,more⟩ := List.any_eq_true.mp more
    obtain ⟨k,_,triple⟩ := List.any_eq_true.mp more
    have p := Bool.and_eq_true_iff.mp triple
    have q := Bool.and_eq_true_iff.mp p.1
    exact free _ _ _ ((adj i j).mp q.1) ((adj i k).mp p.2) ((adj j k).mp q.2)
  have cardAt (i : Fin 7) : count flag i=contacts Q (Q.vertex i) := by
    let L := (List.finRange 7).filter (matrix flag i)
    let S := (Finset.univ : Finset (Fin 7)).filter (fun j=>G.Adj (Q.vertex i) (Q.vertex j))
    have matchList : L.toFinset=S := by
      ext j
      simp only [L,S,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,Finset.mem_filter,Finset.mem_univ]
      exact adj i j
    have nodup := (List.nodup_finRange 7).filter (matrix flag i)
    have card := List.toFinset_card_of_nodup nodup
    change L.toFinset.card=L.length at card
    rw [matchList] at card
    exact card.symm.trans ((fanFact% Erdos556External.TwoPathExtension.filter_card) _).symm
  have fees (h : Fin 4) (U : Finset (ThreeSegmentFan.Exterior P Q apart))
      (missed : ∀ z∈U,∀ r : Fin 4,¬G.Adj (Q.vertex (slot h r)) z.val.val) :
      U.card+12≤score flag h := by
    let Z := ThreeSegmentFan.Exterior P Q apart
    let T := liftOutside P Q apart
    have fit : h.val+3≤6 := by omega
    let A := firstRows T h.val fit
    let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
    let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
    have card (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    have edgeAt {r : Fin 4} {z : Z} (mem : z∈S r) : row r z :=
      (Finset.mem_filter.mp mem).2
    have cap (r s : Fin 4) (separate : r.val+1<s.val) : (S r∩S s).card≤1 := by
      by_contra! more
      let D := {z : Z // z∈S r∩S s}
      have size : Fintype.card D=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
      obtain ⟨choose⟩ : Nonempty (Fin 2 ↪ D) :=
        Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using (show 2≤(S r∩S s).card by omega))
      exact none h.val fit ⟨⟨r,s,separate,fun i=>(choose i).val,fun _ _ eq=>choose.injective (Subtype.ext eq),
        fun i=>edgeAt (Finset.mem_inter.mp (choose i).property).1,
        fun i=>edgeAt (Finset.mem_inter.mp (choose i).property).2⟩⟩
    have empty (r s : Fin 4) (consecutive : r.val+1=s.val) : (S r∩S s).card=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨left,right⟩ := Finset.mem_inter.mp hz
      exact consecutive_disjoint G P Q apart noDetour h.val fit r s consecutive z ⟨edgeAt left,edgeAt right⟩
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have trigger (r s : Fin 4) (ordered : r.val<s.val) (positive : 0<(S r∩S s).card) :
        permitting flag (slot h r) (slot h s)=true := by
      obtain ⟨z,hz⟩ := Finset.card_pos.mp positive
      obtain ⟨left,right⟩ := Finset.mem_inter.mp hz
      have rawLeft := edgeAt left
      have rawRight := edgeAt right
      have triangle : matrix flag (slot h r) (slot h s)=false := by
        apply Bool.eq_false_iff.mpr
        intro eq
        exact free _ _ _ rawLeft.symm rawRight.symm ((adj _ _).mp eq)
      unfold permitting
      rw [triangle]
      simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true_iff]
      constructor
      · split
        · rename_i available
          rw [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro eq
          exact noLift (OddWindowChord.extend_right (fun _ _ e=>e.symm) T
            (i:=h.val+r.val) (j:=h.val+s.val) (by omega) (show h.val+s.val<6 from available.2)
            z.val z.property rawLeft rawRight.symm ((adj _ _).mp eq))
        rfl
      split
      · rename_i available
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro eq
        exact noLift (OddWindowChord.extend_left (fun _ _ e=>e.symm) T
          (i:=h.val+r.val) (j:=h.val+s.val) (by omega) (by omega)
          (show 1≤h.val+r.val from by have : 0<h.val+r.val := available;omega)
          z.val z.property rawLeft rawRight.symm ((adj _ _).mp eq))
      rfl
    have noCross : ¬(0<(S 0∩S 2).card ∧ 0<(S 1∩S 3).card) := by
      rintro ⟨first,last⟩
      obtain ⟨x,xp⟩ := Finset.card_pos.mp first
      obtain ⟨y,yp⟩ := Finset.card_pos.mp last
      obtain ⟨x0,x2⟩ := Finset.mem_inter.mp xp
      obtain ⟨y1,y3⟩ := Finset.mem_inter.mp yp
      exact Odd36CrossCharge.no_crossed_pair G P Q apart noDetour h.val fit x y
        (edgeAt x0).symm (edgeAt x2).symm (edgeAt y1).symm (edgeAt y3).symm
    have price (r s : Fin 4) (gap : r.val+1<s.val) :
        (S r∩S s).card≤(if permitting flag (slot h r) (slot h s) then 1 else 0) := by
      have upper := cap r s gap
      by_cases positive : 0<(S r∩S s).card
      · simp [trigger r s (by omega) positive,upper]
      split <;> omega
    have pairSum : (S 0∩S 2).card+(S 1∩S 3).card≤
        (if permitting flag (slot h 0) (slot h 2) || permitting flag (slot h 1) (slot h 3) then 1 else 0) := by
      have ca := price 0 2 (by decide)
      have cb := price 1 3 (by decide)
      by_cases positive : 0<(S 0∩S 2).card
      · have zero : (S 1∩S 3).card=0 := by
          by_contra! notZero
          exact noCross ⟨positive,by omega⟩
        simp [trigger 0 2 (by decide) positive,zero,cap 0 2 (by decide)]
      by_cases last : 0<(S 1∩S 3).card
      · have zero : (S 0∩S 2).card=0 := by omega
        simp [trigger 1 3 (by decide) last,zero,cap 1 3 (by decide)]
      split <;> omega
    have pairOuter := price 0 3 (by decide)
    have cap01 := empty 0 1 (by decide)
    have cap12 := empty 1 2 (by decide)
    have cap23 := empty 2 3 (by decide)
    have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
    have domain : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
    let E := T.window (D:=3) ⟨h.val,by omega⟩
    have pLimit : fourSum (fun r=>contacts P (A r).val)+3≤p+4 := by
      have paid := OddDiagonalGapBudget.total G P (forgetOutside P E)
        (fun i j=>(E.vertex j).property i) noStandard
      have three : 3≤(p+3+1)/(3+2) := by omega
      have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
      have same (r : Fin 4) : (forgetOutside P E).vertex r=(A r).val := rfl
      have expanded : fourSum (fun r=>contacts P (A r).val)+(p+3+1)/(3+2)≤p+3+1 := by
        simpa [same,four,fourSum,Nat.add_assoc] using paid
      omega
    have total := four_split G minimum P Q apart A
    unfold fourSum at total pLimit
    dsimp only at total pLimit
    rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
      exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at total
    change 4*δ≤_+(contacts Q (Q.vertex (slot h 0))+contacts Q (Q.vertex (slot h 1))+
      contacts Q (Q.vertex (slot h 2))+contacts Q (Q.vertex (slot h 3)))+
        (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at total
    rw [card 0,card 1,card 2,card 3] at total
    have size := split_order G P Q apart
    change Fintype.card V=p+6+2+Fintype.card Z at size
    have separate : Disjoint U (((S 0∪S 1)∪S 2)∪S 3) := by
      apply Finset.disjoint_left.mpr
      intro z hz belongs
      rcases Finset.mem_union.mp belongs with joined|e3
      · rcases Finset.mem_union.mp joined with joined|e2
        · rcases Finset.mem_union.mp joined with e0|e1
          · exact missed z hz 0 (edgeAt e0)
          exact missed z hz 1 (edgeAt e1)
        exact missed z hz 2 (edgeAt e2)
      exact missed z hz 3 (edgeAt e3)
    have orderWithMisses := Finset.card_le_univ (U∪(((S 0∪S 1)∪S 2)∪S 3))
    rw [Finset.card_union_of_disjoint separate] at orderWithMisses
    change U.card+(((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z at orderWithMisses
    unfold score
    simp only [cardAt]
    omega
  have result := verifyOne flag
  unfold checked at result
  rw [noTriangle] at result
  have good : (List.finRange 4).all (fun h=>decide (12≤score flag h))=true :=
    List.all_eq_true.mpr (fun h _=>decide_eq_true (by simpa using fees h ∅ (by simp)))
  simp only [Bool.false_eq_true,ite_false,good,ite_true] at result
  obtain ⟨mode,modeRange,entries⟩ := List.any_eq_true.mp result
  have exactFlag : flag=targetFlag mode := by
    funext i
    exact of_decide_eq_true (List.all_eq_true.mp entries i (List.mem_finRange _))
  exact ⟨mode,List.mem_range.mp modeRange,fun i j=>by rw [←exactFlag];exact adj i j,
    fun h U missed=>by rw [←exactFlag];exact fees h U missed⟩

#print axioms profile
end Erdos556External.Odd27TriangleSixProfiles5
