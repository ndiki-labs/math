module
import all C7TenTriple
namespace Erdos556External.C7TenFinish
open RamseyC9 ExteriorBlockReduction C7NoGift C7TenReturn
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 16384
variable {L R S W : Finset (Fin 25)} {G : Graph 25}

private theorem bound (absent : ¬ContainsExact G 7)
    (clique : ∀ x∈S,∀ y∈S,x≠y→G.Adj x y) : S.card≤6 := by
  by_contra! big
  have enough : 7≤S.card := big
  apply absent
  refine ⟨pick S enough,(pick S enough).injective,fun i=>clique _ (picked _ _ i) _
    (picked _ _ (Erdos556.next i)) ?_⟩
  exact (pick S enough).injective.ne ((by decide +kernel : ∀ i : Fin 7,i≠Erdos556.next i) i)

private theorem money (absent : ¬ContainsExact G 7) (no : NoGift G) (ten : 10≤R.card)
    (free : Independent G R) (apart : Disjoint R W) (thin : Thin G R W)
    (many : 3≤W.card) : W.card≤5 ∧ ∀ x∈W,∃ b∈R,G.Adj x b := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<W.card by omega)
  obtain ⟨b,hb,xb,_⟩ := (allJoined no ten many apart free thin hx hx).1
  have hub (y) (hy : y∈W) : G.Adj y b := by
    obtain ⟨c,hc,xc,yc⟩ := (allJoined no ten many apart free thin hx hy).1
    have same : c=b := Finset.card_le_one.mp (thin _ hx) _ (Finset.mem_filter.mpr ⟨hc,xc⟩)
      _ (Finset.mem_filter.mpr ⟨hb,xb⟩)
    exact same ▸ yc
  have clique : ∀ u∈insert b W,∀ v∈insert b W,u≠v→G.Adj u v := by
    intro u hu v hv diff
    rcases Finset.mem_insert.mp hu with rfl|uW
    · rcases Finset.mem_insert.mp hv with rfl|vW
      · exact (diff rfl).elim
      exact G.symmetric (hub _ vW)
    rcases Finset.mem_insert.mp hv with rfl|vW
    · exact hub _ uW
    exact (allJoined no ten many apart free thin uW vW).2 diff
  have cap := bound absent clique
  rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp apart hb)] at cap
  exact ⟨by omega,fun y hy=>⟨b,hb,hub y hy⟩⟩

private theorem nine (no : NoGift G) (size : L.card=9) (free : Independent G L)
    (apart : Disjoint L S) (many : 4≤S.card) (avoid : ∀ x∈S,∀ a∈L,¬G.Adj x a) :
    ∀ x∈S,∀ y∈S,x≠y→G.Adj x y := by
  intro x hx y hy diff
  have notL : x∉L := fun h=>Finset.disjoint_left.mp apart h hx
  have ten : 10≤(insert x L).card := by rw [Finset.card_insert_of_notMem notL,size]
  have enough : 3≤(S.erase x).card := by rw [Finset.card_erase_of_mem hx];omega
  have ind : Independent G (insert x L) := by
    intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl|ul
    · rcases Finset.mem_insert.mp hv with rfl|vl
      · exact G.loopless _
      exact avoid _ hx _ vl
    rcases Finset.mem_insert.mp hv with rfl|vl
    · exact fun e=>avoid _ hx _ ul (G.symmetric e)
    exact free _ ul _ vl
  have dis : Disjoint (insert x L) (S.erase x) := by
    apply Finset.disjoint_left.mpr
    intro v hv vw
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp vw
    rcases Finset.mem_insert.mp hv with eq|vl
    · exact ne eq
    exact Finset.disjoint_left.mp apart vl mem
  have sub : Thin G (insert x L) (S.erase x) := by
    intro v hv
    have unique (w) (hw : w∈(insert x L).filter (G.Adj v)) : w=x := by
      obtain ⟨mem,e⟩ := Finset.mem_filter.mp hw
      exact (Finset.mem_insert.mp mem).resolve_right
        (fun wl=>avoid _ (Finset.mem_erase.mp hv).2 _ wl e)
    exact Finset.card_le_one.mpr (fun a ha b hb=>(unique a ha).trans (unique b hb).symm)
  have rest := Finset.mem_erase.mpr ⟨diff.symm,hy⟩
  obtain ⟨a,ha,ya,_⟩ := (allJoined no ten enough dis ind sub rest rest).1
  have eq := (Finset.mem_insert.mp ha).resolve_right (fun al=>avoid _ hy _ al ya)
  exact G.symmetric (eq ▸ ya)

theorem contradiction : Goal G L R := by
  intro low minR maxR split left right absent no terms
  let O := Outer L R
  let W := O.filter fun x=>¬Heavy G R x
  let S := O.filter fun x=>Heavy G R x
  have part : S.card+W.card=O.card := Finset.card_filter_add_card_filter_not _
  have account : L.card+R.card+S.card+W.card=25 := by
    have out : O.card=25-(L.card+R.card) := by
      change (L∪R)ᶜ.card=25-(L.card+R.card)
      rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint split]
    omega
  have outW (x) (hx : x∈W) : x∈O := (Finset.mem_filter.mp hx).1
  have outS (x) (hx : x∈S) : x∈O := (Finset.mem_filter.mp hx).1
  have high (x) (hx : x∈S) : Heavy G R x := (Finset.mem_filter.mp hx).2
  have none (x) (hx : x∈O) : x∉L ∧ x∉R := by simpa [O,Outer] using hx
  have light : Thin G R W := by
    intro x hx
    have small : ¬ Heavy G R x := (Finset.mem_filter.mp hx).2
    unfold Heavy at small
    omega
  have dis : Disjoint R W := Finset.disjoint_left.mpr (fun _ a b=>(none _ (outW _ b)).2 a)
  have dS : Disjoint L S := Finset.disjoint_left.mpr (fun _ a b=>(none _ (outS _ b)).1 a)
  have near (x) (hx : x∈S) : ∃ b∈R,G.Adj x b := by
    have two := high _ hx
    unfold Heavy at two
    obtain ⟨b,mem⟩ := Finset.card_pos.mp (show 0<(R.filter (G.Adj x)).card by omega)
    exact ⟨b,Finset.mem_filter.mp mem⟩
  have clean (x) (hx : x∈O) (hit : ∃ b∈R,G.Adj x b) (a) (ha : a∈L) : ¬G.Adj x a := by
    obtain ⟨b,hb,e⟩ := hit
    exact fun edge=>terms.1 _ hx _ ha _ hb edge e
  have avoid (x) (hx : x∈S) := clean x (outS _ hx) (near x hx)
  have cost (large : 11≤R.card) : R.card+W.card≤12 := lightCost no large right dis light
  by_cases small : L.card≤8 ∨ R.card≤10
  · have rule := terms.2.1 small
    have independent : Independent G (L∪S) := by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with xl|xs <;> rcases Finset.mem_union.mp hy with yl|ys
      · exact left _ xl _ yl
      · exact fun e=>avoid _ ys _ xl (G.symmetric e)
      · exact avoid _ xs _ yl
      exact rule _ (outS _ xs) _ (outS _ ys) (high _ xs) (near _ ys)
    have cap := independentLimit no independent
    rw [Finset.card_union_of_disjoint dS] at cap
    have eq : R.card=10 := by by_contra ne;have := cost (by omega);omega
    have many : 3≤W.card := by omega
    obtain ⟨few,touches⟩ := money absent no minR right dis light many
    have A : 10≤(L∪S).card := by rw [Finset.card_union_of_disjoint dS];omega
    have sep : Disjoint (L∪S) W := by
      apply Finset.disjoint_left.mpr
      intro x hx hw
      rcases Finset.mem_union.mp hx with xl|xs
      · exact (none x (outW x hw)).1 xl
      exact (Finset.mem_filter.mp hw).2 (high x xs)
    have dark (x) (hx : x∈W) (a) (ha : a∈L∪S) : ¬G.Adj x a := by
      rcases Finset.mem_union.mp ha with al|as'
      · exact clean x (outW x hx) (touches x hx) a al
      exact fun e=>rule _ (outS _ as') _ (outW _ hx) (high _ as') (touches x hx) (G.symmetric e)
    have weak : Thin G (L∪S) W := by
      intro x hx
      exact Finset.card_le_one.mpr (fun _ ha=>(dark x hx _
        (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).elim)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<W.card by omega)
    have bad := Erdos556External.C7TenFinish.few no A sep independent weak hx (dark x hx)
    omega
  have le := cost (by omega)
  have plenty : 4≤S.card := by omega
  have full := nine no (by omega : L.card=9) left dS plenty avoid
  obtain ⟨K,_,subset,size⟩ := enlarge (Finset.empty_subset S) (by simp : (∅ : Finset (Fin 25)).card≤4) plenty
  exact terms.2.2 (by omega) (by omega) K size (fun _ h=>outS _ (subset h))
    (fun _ h=>high _ (subset h)) (fun _ h _ k=>full _ (subset h) _ (subset k))

#print axioms contradiction
end Erdos556External.C7TenFinish
