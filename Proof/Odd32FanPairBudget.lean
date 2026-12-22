module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd32FanPairBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 8192
universe u

private abbrev Label := Fin 2 × Fin 8

private def near (a b : Label) : Bool :=
  let gap := (a.2.val-b.2.val)+(b.2.val-a.2.val)
  decide ((a.1=b.1 → gap≠1) ∧ (a.1≠b.1 → gap≤1 ∨ 6≤gap))

private def labels (w : Nat) : List Label :=
  (List.finRange 2).flatMap (fun a=>((List.finRange 8).filter (fun j=>j.val<w)).map (fun j=>(a,j)))

private def canChoose : Nat → List Label → Bool
  | 0,_ => true
  | k+1,L => L.any (fun a=>canChoose k (L.filter (fun b=>decide (a≠b) && near a b)))

private theorem choose_of_list (D L : List Label)
    (subset : ∀ a∈D,a∈L) (all : D.Pairwise (fun a b=>a≠b ∧ near a b=true)) :
    canChoose D.length L=true := by
  induction D generalizing L with
  | nil => rfl
  | cons a rest ih =>
    unfold List.length canChoose
    apply List.any_eq_true.mpr
    refine ⟨a,subset a (by simp),?_⟩
    have pair := List.pairwise_cons.mp all
    apply ih _ ?_ pair.2
    intro b hb
    exact List.mem_filter.mpr ⟨subset b (by simp [hb]),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (pair.1 b hb).1,(pair.1 b hb).2⟩⟩

private theorem bucket_bound (w k : Nat) (D : Finset Label)
    (width : ∀ a∈D,a.2.val<w) (pair : ∀ a∈D,∀ b∈D,a≠b → near a b=true)
    (audit : canChoose (k+1) (labels w)=false) : D.card≤k := by
  by_contra! extra
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=k+1) (s:=D) (by omega : k+1≤D.card)
  have all : F.toList.Pairwise (fun a b=>a≠b ∧ near a b=true) :=
    (List.nodup_iff_pairwise_ne.mp F.nodup_toList).imp_of_mem
      (fun ha hb ne=>⟨ne,pair _ (sub (Finset.mem_toList.mp ha)) _ (sub (Finset.mem_toList.mp hb)) ne⟩)
  have covers (a : Label) (ha : a∈F.toList) : a∈labels w := by
    apply List.mem_flatMap.mpr
    refine ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,?_,Prod.ext rfl rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (width a (sub (Finset.mem_toList.mp ha)))⟩
  have yes := choose_of_list F.toList (labels w) covers all
  rw [Finset.length_toList,count,audit] at yes
  contradiction

private theorem six : canChoose 4 (labels 6)=false := by decide +kernel
private theorem seven : canChoose 5 (labels 7)=false := by decide +kernel
private theorem eight : canChoose 5 (labels 8)=false := by decide +kernel

private theorem count {n : Nat} (D : Finset (Fin 2 × Fin n)) (long : 18≤n)
    (same : ∀ a∈D,∀ b∈D,a.1=b.1 → a.2.val<b.2.val → b.2.val-a.2.val≠1)
    (other : ∀ a∈D,∀ b∈D,a.1≠b.1 → a.2.val<b.2.val →
      b.2.val-a.2.val≤1 ∨ 6≤b.2.val-a.2.val) : D.card≤(n+1)/2 := by
  let inside (s w : Nat) := D.filter (fun a=>s≤a.2.val ∧ a.2.val<s+w)
  have countSmall (s w k : Nat) (small : w≤8)
      (audit : canChoose (k+1) (labels w)=false) : (inside s w).card≤k := by
    let lift (a : Fin 2 × Fin n) : Label :=
      ⟨a.1,⟨(a.2.val-s)%8,Nat.mod_lt _ (by decide)⟩⟩
    have facts {a} (ha : a∈inside s w) : a∈D ∧ s≤a.2.val ∧ a.2.val<s+w :=
      Finset.mem_filter.mp ha
    have val_eq {a} (ha : a∈inside s w) : (lift a).2.val=a.2.val-s :=
      Nat.mod_eq_of_lt (by have h:=facts ha;omega)
    have once : Set.InjOn lift (↑(inside s w) : Set (Fin 2 × Fin n)) := by
      intro a ha b hb eq
      have first : a.1=b.1 := congrArg (fun z : Label=>z.1) eq
      have later := congrArg (fun v : Label=>v.2.val) eq
      rw [val_eq ha,val_eq hb] at later
      have ha₁ := (facts ha).2.1
      have hb₁ := (facts hb).2.1
      exact Prod.ext first (Fin.ext (by omega))
    have fit (a : Label) (ha : a∈(inside s w).image lift) : a.2.val<w := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      rw [val_eq hb]
      have h := facts hb
      omega
    have pair (x) (hx : x∈(inside s w).image lift) (y)
        (hy : y∈(inside s w).image lift) (_ : x≠y) : near x y=true := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      unfold near
      apply decide_eq_true
      rw [val_eq ha,val_eq hb]
      have ha₁ := (facts ha).2.1
      have hb₁ := (facts hb).2.1
      rcases lt_trichotomy a.2.val b.2.val with earlier|equal|later
      · have gap : (a.2.val-s-(b.2.val-s))+(b.2.val-s-(a.2.val-s))=b.2.val-a.2.val := by omega
        rw [gap]
        exact ⟨fun eq=>same a (facts ha).1 b (facts hb).1 eq earlier,
          fun ne=>other a (facts ha).1 b (facts hb).1 ne earlier⟩
      · rw [equal]
        simp
      have gap : (a.2.val-s-(b.2.val-s))+(b.2.val-s-(a.2.val-s))=a.2.val-b.2.val := by omega
      rw [gap]
      exact ⟨fun eq=>same b (facts hb).1 a (facts ha).1 eq.symm later,
        fun ne=>other b (facts hb).1 a (facts ha).1 (Ne.symm ne) later⟩
    have bound := bucket_bound w k ((inside s w).image lift) fit pair audit
    rwa [Finset.card_image_of_injOn once] at bound
  have split (s u v : Nat) : (inside s (u+v)).card=(inside s u).card+(inside (s+u) v).card := by
    have separate : Disjoint (inside s u) (inside (s+u) v) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have one := (Finset.mem_filter.mp ha).2
      have two := (Finset.mem_filter.mp hb).2
      omega
    rw [←Finset.card_union_of_disjoint separate]
    congr 1
    ext a
    simp only [inside,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨ha,lo,hi⟩
      by_cases before : a.2.val<s+u
      · exact Or.inl ⟨ha,lo,before⟩
      exact Or.inr ⟨ha,by omega,by omega⟩
    rintro (⟨ha,lo,hi⟩|⟨ha,lo,hi⟩) <;> exact ⟨ha,by omega,by omega⟩
  have pack (w : Nat) (room : 18≤w) (s : Nat) : (inside s w).card≤(w+1)/2 := by
    induction w using Nat.strong_induction_on generalizing s with
    | ind w ih =>
      by_cases high : 24≤w
      · have left := countSmall s 6 3 (by decide) six
        have right := ih (w-6) (by omega) (by omega) (s+6)
        have combined := split s 6 (w-6)
        rw [show 6+(w-6)=w by omega] at combined
        omega
      rcases (show w=18 ∨ w=19 ∨ w=20 ∨ w=21 ∨ w=22 ∨ w=23 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl
      · have h1 := countSmall s 6 3 (by decide) six
        have h2 := countSmall (s+6) 6 3 (by decide) six
        have h3 := countSmall (s+6+6) 6 3 (by decide) six
        have h4 := split s 6 12
        have h5 := split (s+6) 6 6
        simp only [Nat.reduceAdd] at h4 h5
        omega
      · have h1 := countSmall s 6 3 (by decide) six
        have h2 := countSmall (s+6) 6 3 (by decide) six
        have h3 := countSmall (s+6+6) 7 4 (by decide) seven
        have h4 := split s 6 13
        have h5 := split (s+6) 6 7
        simp only [Nat.reduceAdd] at h4 h5
        omega
      · have h1 := countSmall s 6 3 (by decide) six
        have h2 := countSmall (s+6) 6 3 (by decide) six
        have h3 := countSmall (s+6+6) 8 4 (by decide) eight
        have h4 := split s 6 14
        have h5 := split (s+6) 6 8
        simp only [Nat.reduceAdd] at h4 h5
        omega
      · have h1 := countSmall s 6 3 (by decide) six
        have h2 := countSmall (s+6) 7 4 (by decide) seven
        have h3 := countSmall (s+6+7) 8 4 (by decide) eight
        have h4 := split s 6 15
        have h5 := split (s+6) 7 8
        simp only [Nat.reduceAdd] at h4 h5
        omega
      · have h1 := countSmall s 6 3 (by decide) six
        have h2 := countSmall (s+6) 8 4 (by decide) eight
        have h3 := countSmall (s+6+8) 8 4 (by decide) eight
        have h4 := split s 6 16
        have h5 := split (s+6) 8 8
        simp only [Nat.reduceAdd] at h4 h5
        omega
      · have h1 := countSmall s 7 4 (by decide) seven
        have h2 := countSmall (s+7) 8 4 (by decide) eight
        have h3 := countSmall (s+7+8) 8 4 (by decide) eight
        have h4 := split s 7 16
        have h5 := split (s+7) 8 8
        simp only [Nat.reduceAdd] at h4 h5
        omega
  have all : inside 0 n=D := by
    ext a
    simp [inside]
  simpa only [all] using pack n long 0

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (x y : V) (long : 17≤p)
    (xo : ∀ i,P.vertex i≠x) (yo : ∀ i,P.vertex i≠y) (noStandard : ¬Extends P)
    (cross : ∀ i j : Fin (p+1),i.val+2≤j.val → j.val ≤ i.val+5 →
      ¬((G.Adj x (P.vertex i) ∧ G.Adj y (P.vertex j)) ∨
        (G.Adj y (P.vertex i) ∧ G.Adj x (P.vertex j)))) :
    contacts P x+contacts P y≤(p+2)/2 := by
  classical
  let W (i : Fin 2) := if i=0 then x else y
  let D := (Finset.univ : Finset (Fin 2×Fin (p+1))).filter (fun a=>G.Adj (W a.1) (P.vertex a.2))
  have edge {a} (ha : a∈D) : G.Adj (W a.1) (P.vertex a.2) := (Finset.mem_filter.mp ha).2
  have out (a : Fin 2) (i : Fin (p+1)) : P.vertex i≠W a := by
    by_cases zero : a=0 <;> simp [W,zero,xo,yo]
  have same (a) (ha : a∈D) (b) (hb : b∈D) (eq : a.1=b.1) (_ : a.2.val<b.2.val) :
      b.2.val-a.2.val≠1 := by
    intro gap
    apply noStandard
    exact CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P (W a.1)
      (out a.1) a.2 b.2 (by omega) (edge ha) (eq.symm ▸ edge hb)
  have other (a) (ha : a∈D) (b) (hb : b∈D) (ne : a.1≠b.1) (_ : a.2.val<b.2.val) :
      b.2.val-a.2.val≤1 ∨ 6≤b.2.val-a.2.val := by
    by_contra! close
    apply cross a.2 b.2 (by omega) (by omega)
    have first := edge ha
    have last := edge hb
    have binary (a : Fin 2) : a=0 ∨ a=1 := by omega
    rcases binary a.1 with l|l <;> rcases binary b.1 with r|r
    · exact False.elim (ne (l.trans r.symm))
    · exact Or.inl ⟨by simpa [W,l] using first,by simpa [W,r] using last⟩
    · exact Or.inr ⟨by simpa [W,l] using first,by simpa [W,r] using last⟩
    · exact False.elim (ne (l.trans r.symm))
  have capped := count D (by omega) same other
  let ev : {a : Fin 2 × Fin (p+1) // G.Adj (W a.1) (P.vertex a.2)} ≃
      (Σ k : Fin 2, {j : Fin (p+1) // G.Adj (W k) (P.vertex j)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,
      fun a=>⟨(a.1,a.2.val),a.2.property⟩,
      by rintro ⟨⟨a,b⟩,e⟩;rfl,by rintro ⟨a,⟨b,e⟩⟩;rfl⟩
  have countExact : D.card=∑ k : Fin 2,contacts P (W k) := by
    rw [←Fintype.card_subtype (fun a : Fin 2×Fin (p+1)=>G.Adj (W a.1) (P.vertex a.2)),
      Fintype.card_congr ev,Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rw [countExact,show p+1+1=p+2 by omega] at capped
  have all : (Finset.univ : Finset (Fin 2))={0,1} := by decide
  simpa [all,W] using capped

#print axioms bound
end Erdos556External.Odd32FanPairBudget
