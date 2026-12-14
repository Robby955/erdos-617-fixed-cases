module
public import New617.RankRestart
public import New617.Table1
public import New617.Table2
public import New617.Table3
public import New617.Table4
public import New617.Table5
public import New617.Table6
public import New617.Table7
public import New617.Table8
public import New617.Table9
public import New617.Table10
public import New617.Table11
public import New617.Table12
public import New617.Table13
public import New617.Table14
public import New617.Table15
public import New617.Table16
public import New617.Table17
public import New617.Table18
public import New617.Table19
public import New617.Table20
public import New617.Table21
public import New617.Table22
public import New617.Table23
public import New617.Table24
public import New617.Table25
public import New617.Table26
public import New617.Table27
public import New617.Table28
public import New617.Table29
public import New617.Table30
public import New617.Table31
public import New617.Table32
public import New617.Table33
public import New617.Table34
public import New617.Table35
public import New617.Table36
public import New617.Table37
public import New617.Table38
public import New617.Table39
public import New617.Table40
public import New617.Table41
public import New617.Table42
public import New617.Table43
public import New617.Table44
public import New617.Table45
public import New617.Table46
public import New617.Table47
public import New617.Table48
public import New617.Table49
public import New617.Table50
public import New617.Table51
public import New617.Table52
public import New617.Table53
public import New617.Table54
public import New617.Table55
public import New617.Table56
public import New617.Table57
public import New617.Table58
public import New617.Table59
public import New617.Table60
public import New617.Table61
public import New617.Table62
public import New617.Table63
public import New617.Table64
public import New617.Table65
public import New617.Table66
public import New617.Table67
public import New617.Table68
public import New617.Table69
public import New617.Table70
public import New617.Table71
public import New617.Table72
public import New617.Table73
public import New617.Table74
public import New617.Table75
public import New617.Table76
public import New617.Table77
public import New617.Table78
public import New617.Table79

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace CaseA
set_option maxHeartbeats 12000000 in
theorem seed_exists {V : Type*} (P : Finset V) (d : V → ℝ)
    (sz : 139900 ≤ P.card) (nn : ∀ i ∈ P, 0 ≤ d i) (low : ∑ i ∈ P, d i < 1) :
    ∃ c T, Seed c P T d := by
  by_contra! no
  have h0 : Spent P d 0 1 := ⟨∅,empty_subset _,rfl,by simpa using low⟩
  have h1 : Spent P d 17 0.84929466 := by
    have t := next_rank sz nn no table1 h0 (by decide) (by change 1 ≤ (1 : ℝ); exact le_rfl)
    change Spent P d 17 (1 - (((16:ℕ):ℝ)+1-(0:ℕ))*0.00886502) at t
    norm_num at t ⊢
    exact t
  have h2 : Spent P d 28 0.7421746 := by
    have t := next_rank_restart sz nn no table2 h1 (by decide) (by change 0.84929466 ≤ (0.84929466 : ℝ); exact le_rfl) low
    change Spent P d 28 (1-(((27:ℕ):ℝ)+1)*0.00920805) at t
    norm_num at t ⊢
    exact t
  have h3 : Spent P d 35 0.6666201 := by
    have t := next_rank_restart sz nn no table3 h2 (by decide) (by change 0.7421746 ≤ (0.7421746 : ℝ); exact le_rfl) low
    change Spent P d 35 (1-(((34:ℕ):ℝ)+1)*0.00952514) at t
    norm_num at t ⊢
    exact t
  have h4 : Spent P d 40 0.6103 := by
    have t := next_rank_restart sz nn no table4 h3 (by decide) (by change 0.6666201 ≤ (0.6666201 : ℝ); exact le_rfl) low
    change Spent P d 40 (1-(((39:ℕ):ℝ)+1)*0.0097425) at t
    norm_num at t ⊢
    exact t
  have h5 : Spent P d 43 0.56795234 := by
    have t := next_rank_restart sz nn no table5 h4 (by decide) (by change 0.6103 ≤ (0.6103 : ℝ); exact le_rfl) low
    change Spent P d 43 (1-(((42:ℕ):ℝ)+1)*0.01004762) at t
    norm_num at t ⊢
    exact t
  have h6 : Spent P d 45 0.53498665 := by
    have t := next_rank_restart sz nn no table6 h5 (by decide) (by change 0.56795234 ≤ (0.56795234 : ℝ); exact le_rfl) low
    change Spent P d 45 (1-(((44:ℕ):ℝ)+1)*0.01033363) at t
    norm_num at t ⊢
    exact t
  have h7 : Spent P d 46 0.51840714 := by
    have t := next_rank_retry sz nn no table7 h6 (by decide) (by change 0.53498665 ≤ (0.53498665 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01046941) at t
    norm_num at t ⊢
    exact t
  have h8 : Spent P d 46 0.5055736 := by
    have t := next_rank_retry sz nn no table8 h7 (by decide) (by change 0.51840714 ≤ (0.51840714 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.0107484) at t
    norm_num at t ⊢
    exact t
  have h9 : Spent P d 46 0.49553042 := by
    have t := next_rank_retry sz nn no table9 h8 (by decide) (by change 0.5055736 ≤ (0.5055736 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01096673) at t
    norm_num at t ⊢
    exact t
  have h10 : Spent P d 46 0.48761198 := by
    have t := next_rank_retry sz nn no table10 h9 (by decide) (by change 0.49553042 ≤ (0.49553042 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01113887) at t
    norm_num at t ⊢
    exact t
  have h11 : Spent P d 46 0.48133574 := by
    have t := next_rank_retry sz nn no table11 h10 (by decide) (by change 0.48761198 ≤ (0.48761198 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01127531) at t
    norm_num at t ⊢
    exact t
  have h12 : Spent P d 46 0.4763429 := by
    have t := next_rank_retry sz nn no table12 h11 (by decide) (by change 0.48133574 ≤ (0.48133574 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01138385) at t
    norm_num at t ⊢
    exact t
  have h13 : Spent P d 46 0.47236068 := by
    have t := next_rank_retry sz nn no table13 h12 (by decide) (by change 0.4763429 ≤ (0.4763429 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01147042) at t
    norm_num at t ⊢
    exact t
  have h14 : Spent P d 46 0.46917794 := by
    have t := next_rank_retry sz nn no table14 h13 (by decide) (by change 0.47236068 ≤ (0.47236068 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01153961) at t
    norm_num at t ⊢
    exact t
  have h15 : Spent P d 46 0.46663092 := by
    have t := next_rank_retry sz nn no table15 h14 (by decide) (by change 0.46917794 ≤ (0.46917794 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01159498) at t
    norm_num at t ⊢
    exact t
  have h16 : Spent P d 46 0.46459036 := by
    have t := next_rank_retry sz nn no table16 h15 (by decide) (by change 0.46663092 ≤ (0.46663092 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01163934) at t
    norm_num at t ⊢
    exact t
  have h17 : Spent P d 46 0.4629546 := by
    have t := next_rank_retry sz nn no table17 h16 (by decide) (by change 0.46459036 ≤ (0.46459036 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.0116749) at t
    norm_num at t ⊢
    exact t
  have h18 : Spent P d 46 0.46164222 := by
    have t := next_rank_retry sz nn no table18 h17 (by decide) (by change 0.4629546 ≤ (0.4629546 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01170343) at t
    norm_num at t ⊢
    exact t
  have h19 : Spent P d 46 0.46058882 := by
    have t := next_rank_retry sz nn no table19 h18 (by decide) (by change 0.46164222 ≤ (0.46164222 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01172633) at t
    norm_num at t ⊢
    exact t
  have h20 : Spent P d 46 0.45974288 := by
    have t := next_rank_retry sz nn no table20 h19 (by decide) (by change 0.46058882 ≤ (0.46058882 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01174472) at t
    norm_num at t ⊢
    exact t
  have h21 : Spent P d 46 0.45906346 := by
    have t := next_rank_retry sz nn no table21 h20 (by decide) (by change 0.45974288 ≤ (0.45974288 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01175949) at t
    norm_num at t ⊢
    exact t
  have h22 : Spent P d 46 0.4585179 := by
    have t := next_rank_retry sz nn no table22 h21 (by decide) (by change 0.45906346 ≤ (0.45906346 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01177135) at t
    norm_num at t ⊢
    exact t
  have h23 : Spent P d 46 0.45807952 := by
    have t := next_rank_retry sz nn no table23 h22 (by decide) (by change 0.4585179 ≤ (0.4585179 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01178088) at t
    norm_num at t ⊢
    exact t
  have h24 : Spent P d 46 0.45772716 := by
    have t := next_rank_retry sz nn no table24 h23 (by decide) (by change 0.45807952 ≤ (0.45807952 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01178854) at t
    norm_num at t ⊢
    exact t
  have h25 : Spent P d 46 0.45744426 := by
    have t := next_rank_retry sz nn no table25 h24 (by decide) (by change 0.45772716 ≤ (0.45772716 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01179469) at t
    norm_num at t ⊢
    exact t
  have h26 : Spent P d 46 0.45721656 := by
    have t := next_rank_retry sz nn no table26 h25 (by decide) (by change 0.45744426 ≤ (0.45744426 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01179964) at t
    norm_num at t ⊢
    exact t
  have h27 : Spent P d 46 0.45703348 := by
    have t := next_rank_retry sz nn no table27 h26 (by decide) (by change 0.45721656 ≤ (0.45721656 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01180362) at t
    norm_num at t ⊢
    exact t
  have h28 : Spent P d 46 0.45688674 := by
    have t := next_rank_retry sz nn no table28 h27 (by decide) (by change 0.45703348 ≤ (0.45703348 : ℝ); exact le_rfl) low
    change Spent P d 46 (1-((46:ℕ):ℝ)*0.01180681) at t
    norm_num at t ⊢
    exact t
  have h29 : Spent P d 47 0.44495914 := by
    have t := next_rank_restart sz nn no table29 h28 (by decide) (by change 0.45688674 ≤ (0.45688674 : ℝ); exact le_rfl) low
    change Spent P d 47 (1-(((46:ℕ):ℝ)+1)*0.01180938) at t
    norm_num at t ⊢
    exact t
  have h30 : Spent P d 48 0.43305616 := by
    have t := next_rank_restart sz nn no table30 h29 (by decide) (by change 0.44495914 ≤ (0.44495914 : ℝ); exact le_rfl) low
    change Spent P d 48 (1-(((47:ℕ):ℝ)+1)*0.01181133) at t
    norm_num at t ⊢
    exact t
  have h31 : Spent P d 49 0.42124189 := by
    have t := next_rank_restart sz nn no table31 h30 (by decide) (by change 0.43305616 ≤ (0.43305616 : ℝ); exact le_rfl) low
    change Spent P d 49 (1-(((48:ℕ):ℝ)+1)*0.01181139) at t
    norm_num at t ⊢
    exact t
  have h32 : Spent P d 50 0.40943172 := by
    have t := next_rank sz nn no table32 h31 (by decide) (by change 0.42124189 ≤ (0.42124189 : ℝ); exact le_rfl)
    change Spent P d 50 (0.42124189 - (((49:ℕ):ℝ)+1-(49:ℕ))*0.01181017) at t
    norm_num at t ⊢
    exact t
  have h33 : Spent P d 51 0.3976225 := by
    have t := next_rank sz nn no table33 h32 (by decide) (by change 0.40943172 ≤ (0.40943172 : ℝ); exact le_rfl)
    change Spent P d 51 (0.40943172 - (((50:ℕ):ℝ)+1-(50:ℕ))*0.01180922) at t
    norm_num at t ⊢
    exact t
  have h34 : Spent P d 52 0.38581384 := by
    have t := next_rank sz nn no table34 h33 (by decide) (by change 0.3976225 ≤ (0.3976225 : ℝ); exact le_rfl)
    change Spent P d 52 (0.3976225 - (((51:ℕ):ℝ)+1-(51:ℕ))*0.01180866) at t
    norm_num at t ⊢
    exact t
  have h35 : Spent P d 53 0.37400525 := by
    have t := next_rank sz nn no table35 h34 (by decide) (by change 0.38581384 ≤ (0.38581384 : ℝ); exact le_rfl)
    change Spent P d 53 (0.38581384 - (((52:ℕ):ℝ)+1-(52:ℕ))*0.01180859) at t
    norm_num at t ⊢
    exact t
  have h36 : Spent P d 54 0.36219616 := by
    have t := next_rank sz nn no table36 h35 (by decide) (by change 0.37400525 ≤ (0.37400525 : ℝ); exact le_rfl)
    change Spent P d 54 (0.37400525 - (((53:ℕ):ℝ)+1-(53:ℕ))*0.01180909) at t
    norm_num at t ⊢
    exact t
  have h37 : Spent P d 55 0.35038589 := by
    have t := next_rank sz nn no table37 h36 (by decide) (by change 0.36219616 ≤ (0.36219616 : ℝ); exact le_rfl)
    change Spent P d 55 (0.36219616 - (((54:ℕ):ℝ)+1-(54:ℕ))*0.01181027) at t
    norm_num at t ⊢
    exact t
  have h38 : Spent P d 56 0.33851568 := by
    have t := next_rank_restart sz nn no table38 h37 (by decide) (by change 0.35038589 ≤ (0.35038589 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-(((55:ℕ):ℝ)+1)*0.01181222) at t
    norm_num at t ⊢
    exact t
  have h39 : Spent P d 56 0.33828832 := by
    have t := next_rank_retry sz nn no table39 h38 (by decide) (by change 0.33851568 ≤ (0.33851568 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01181628) at t
    norm_num at t ⊢
    exact t
  have h40 : Spent P d 56 0.33802176 := by
    have t := next_rank_retry sz nn no table40 h39 (by decide) (by change 0.33828832 ≤ (0.33828832 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01182104) at t
    norm_num at t ⊢
    exact t
  have h41 : Spent P d 56 0.33770928 := by
    have t := next_rank_retry sz nn no table41 h40 (by decide) (by change 0.33802176 ≤ (0.33802176 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01182662) at t
    norm_num at t ⊢
    exact t
  have h42 : Spent P d 56 0.33734304 := by
    have t := next_rank_retry sz nn no table42 h41 (by decide) (by change 0.33770928 ≤ (0.33770928 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01183316) at t
    norm_num at t ⊢
    exact t
  have h43 : Spent P d 56 0.33691408 := by
    have t := next_rank_retry sz nn no table43 h42 (by decide) (by change 0.33734304 ≤ (0.33734304 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01184082) at t
    norm_num at t ⊢
    exact t
  have h44 : Spent P d 56 0.33641064 := by
    have t := next_rank_retry sz nn no table44 h43 (by decide) (by change 0.33691408 ≤ (0.33691408 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01184981) at t
    norm_num at t ⊢
    exact t
  have h45 : Spent P d 56 0.33581984 := by
    have t := next_rank_retry sz nn no table45 h44 (by decide) (by change 0.33641064 ≤ (0.33641064 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01186036) at t
    norm_num at t ⊢
    exact t
  have h46 : Spent P d 56 0.33512656 := by
    have t := next_rank_retry sz nn no table46 h45 (by decide) (by change 0.33581984 ≤ (0.33581984 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01187274) at t
    norm_num at t ⊢
    exact t
  have h47 : Spent P d 56 0.33431232 := by
    have t := next_rank_retry sz nn no table47 h46 (by decide) (by change 0.33512656 ≤ (0.33512656 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01188728) at t
    norm_num at t ⊢
    exact t
  have h48 : Spent P d 56 0.33335528 := by
    have t := next_rank_retry sz nn no table48 h47 (by decide) (by change 0.33431232 ≤ (0.33431232 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01190437) at t
    norm_num at t ⊢
    exact t
  have h49 : Spent P d 56 0.33222968 := by
    have t := next_rank_retry sz nn no table49 h48 (by decide) (by change 0.33335528 ≤ (0.33335528 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01192447) at t
    norm_num at t ⊢
    exact t
  have h50 : Spent P d 56 0.33090416 := by
    have t := next_rank_retry sz nn no table50 h49 (by decide) (by change 0.33222968 ≤ (0.33222968 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01194814) at t
    norm_num at t ⊢
    exact t
  have h51 : Spent P d 56 0.32934176 := by
    have t := next_rank_retry sz nn no table51 h50 (by decide) (by change 0.33090416 ≤ (0.33090416 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01197604) at t
    norm_num at t ⊢
    exact t
  have h52 : Spent P d 56 0.32749824 := by
    have t := next_rank_retry sz nn no table52 h51 (by decide) (by change 0.32934176 ≤ (0.32934176 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01200896) at t
    norm_num at t ⊢
    exact t
  have h53 : Spent P d 56 0.32531872 := by
    have t := next_rank_retry sz nn no table53 h52 (by decide) (by change 0.32749824 ≤ (0.32749824 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01204788) at t
    norm_num at t ⊢
    exact t
  have h54 : Spent P d 56 0.32273824 := by
    have t := next_rank_retry sz nn no table54 h53 (by decide) (by change 0.32531872 ≤ (0.32531872 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01209396) at t
    norm_num at t ⊢
    exact t
  have h55 : Spent P d 56 0.31967616 := by
    have t := next_rank_retry sz nn no table55 h54 (by decide) (by change 0.32273824 ≤ (0.32273824 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01214864) at t
    norm_num at t ⊢
    exact t
  have h56 : Spent P d 56 0.31603336 := by
    have t := next_rank_retry sz nn no table56 h55 (by decide) (by change 0.31967616 ≤ (0.31967616 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01221369) at t
    norm_num at t ⊢
    exact t
  have h57 : Spent P d 56 0.31168664 := by
    have t := next_rank_retry sz nn no table57 h56 (by decide) (by change 0.31603336 ≤ (0.31603336 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01229131) at t
    norm_num at t ⊢
    exact t
  have h58 : Spent P d 56 0.30648256 := by
    have t := next_rank_retry sz nn no table58 h57 (by decide) (by change 0.31168664 ≤ (0.31168664 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01238424) at t
    norm_num at t ⊢
    exact t
  have h59 : Spent P d 56 0.30022568 := by
    have t := next_rank_retry sz nn no table59 h58 (by decide) (by change 0.30648256 ≤ (0.30648256 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01249597) at t
    norm_num at t ⊢
    exact t
  have h60 : Spent P d 56 0.2926668 := by
    have t := next_rank_retry sz nn no table60 h59 (by decide) (by change 0.30022568 ≤ (0.30022568 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01263095) at t
    norm_num at t ⊢
    exact t
  have h61 : Spent P d 56 0.28348056 := by
    have t := next_rank_retry sz nn no table61 h60 (by decide) (by change 0.2926668 ≤ (0.2926668 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01279499) at t
    norm_num at t ⊢
    exact t
  have h62 : Spent P d 56 0.27223912 := by
    have t := next_rank_retry sz nn no table62 h61 (by decide) (by change 0.28348056 ≤ (0.28348056 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01299573) at t
    norm_num at t ⊢
    exact t
  have h63 : Spent P d 56 0.25845192 := by
    have t := next_rank_retry sz nn no table63 h62 (by decide) (by change 0.27223912 ≤ (0.27223912 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01324193) at t
    norm_num at t ⊢
    exact t
  have h64 : Spent P d 56 0.24543584 := by
    have t := next_rank_retry sz nn no table64 h63 (by decide) (by change 0.25845192 ≤ (0.25845192 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01347436) at t
    norm_num at t ⊢
    exact t
  have h65 : Spent P d 56 0.23618072 := by
    have t := next_rank_retry sz nn no table65 h64 (by decide) (by change 0.24543584 ≤ (0.24543584 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01363963) at t
    norm_num at t ⊢
    exact t
  have h66 : Spent P d 56 0.23011872 := by
    have t := next_rank_retry sz nn no table66 h65 (by decide) (by change 0.23618072 ≤ (0.23618072 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01374788) at t
    norm_num at t ⊢
    exact t
  have h67 : Spent P d 56 0.22625248 := by
    have t := next_rank_retry sz nn no table67 h66 (by decide) (by change 0.23011872 ≤ (0.23011872 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01381692) at t
    norm_num at t ⊢
    exact t
  have h68 : Spent P d 56 0.22381032 := by
    have t := next_rank_retry sz nn no table68 h67 (by decide) (by change 0.22625248 ≤ (0.22625248 : ℝ); exact le_rfl) low
    change Spent P d 56 (1-((56:ℕ):ℝ)*0.01386053) at t
    norm_num at t ⊢
    exact t
  have h69 : Spent P d 57 0.20838514 := by
    have t := next_rank_restart sz nn no table69 h68 (by decide) (by change 0.22381032 ≤ (0.22381032 : ℝ); exact le_rfl) low
    change Spent P d 57 (1-(((56:ℕ):ℝ)+1)*0.01388798) at t
    norm_num at t ⊢
    exact t
  have h70 : Spent P d 58 0.19456734 := by
    have t := next_rank sz nn no table70 h69 (by decide) (by change 0.20838514 ≤ (0.20838514 : ℝ); exact le_rfl)
    change Spent P d 58 (0.20838514 - (((57:ℕ):ℝ)+1-(57:ℕ))*0.0138178) at t
    norm_num at t ⊢
    exact t
  have h71 : Spent P d 59 0.18084781 := by
    have t := next_rank sz nn no table71 h70 (by decide) (by change 0.19456734 ≤ (0.19456734 : ℝ); exact le_rfl)
    change Spent P d 59 (0.19456734 - (((58:ℕ):ℝ)+1-(58:ℕ))*0.01371953) at t
    norm_num at t ⊢
    exact t
  have h72 : Spent P d 61 0.15416505 := by
    have t := next_rank sz nn no table72 h71 (by decide) (by change 0.18084781 ≤ (0.18084781 : ℝ); exact le_rfl)
    change Spent P d 61 (0.18084781 - (((60:ℕ):ℝ)+1-(59:ℕ))*0.01334138) at t
    norm_num at t ⊢
    exact t
  have h73 : Spent P d 63 0.12803557 := by
    have t := next_rank sz nn no table73 h72 (by decide) (by change 0.15416505 ≤ (0.15416505 : ℝ); exact le_rfl)
    change Spent P d 63 (0.15416505 - (((62:ℕ):ℝ)+1-(61:ℕ))*0.01306474) at t
    norm_num at t ⊢
    exact t
  have h74 : Spent P d 65 0.10256487 := by
    have t := next_rank sz nn no table74 h73 (by decide) (by change 0.12803557 ≤ (0.12803557 : ℝ); exact le_rfl)
    change Spent P d 65 (0.12803557 - (((64:ℕ):ℝ)+1-(63:ℕ))*0.01273535) at t
    norm_num at t ⊢
    exact t
  have h75 : Spent P d 67 0.07793955 := by
    have t := next_rank sz nn no table75 h74 (by decide) (by change 0.10256487 ≤ (0.10256487 : ℝ); exact le_rfl)
    change Spent P d 67 (0.10256487 - (((66:ℕ):ℝ)+1-(65:ℕ))*0.01231266) at t
    norm_num at t ⊢
    exact t
  have h76 : Spent P d 69 0.05454619 := by
    have t := next_rank sz nn no table76 h75 (by decide) (by change 0.07793955 ≤ (0.07793955 : ℝ); exact le_rfl)
    change Spent P d 69 (0.07793955 - (((68:ℕ):ℝ)+1-(67:ℕ))*0.01169668) at t
    norm_num at t ⊢
    exact t
  have h77 : Spent P d 71 0.03257329 := by
    have t := next_rank sz nn no table77 h76 (by decide) (by change 0.05454619 ≤ (0.05454619 : ℝ); exact le_rfl)
    change Spent P d 71 (0.05454619 - (((70:ℕ):ℝ)+1-(69:ℕ))*0.01098645) at t
    norm_num at t ⊢
    exact t
  have h78 : Spent P d 73 0.01219999 := by
    have t := next_rank sz nn no table78 h77 (by decide) (by change 0.03257329 ≤ (0.03257329 : ℝ); exact le_rfl)
    change Spent P d 73 (0.03257329 - (((72:ℕ):ℝ)+1-(71:ℕ))*0.01018665) at t
    norm_num at t ⊢
    exact t
  have h79 : Spent P d 75 (-0.00505573) := by
    have t := next_rank sz nn no table79 h78 (by decide) (by change 0.01219999 ≤ (0.01219999 : ℝ); exact le_rfl)
    change Spent P d 75 (0.01219999 - (((74:ℕ):ℝ)+1-(73:ℕ))*0.00862786) at t
    norm_num at t ⊢
    exact t
  obtain ⟨S,_,_,h⟩ := h79
  have q : 0 ≤ ∑ i ∈ P \ S, d i := sum_nonneg fun _ h => nn _ (mem_sdiff.mp h).1
  linarith only [h,q]
end CaseA
