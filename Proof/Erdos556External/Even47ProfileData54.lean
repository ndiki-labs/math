module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 54. -/
namespace Erdos556External.Even47ProfileData54

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<215 then
    if s<107 then
      if s<53 then
        if s<26 then
          if s<13 then
            if s<6 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<4 then
                  3
                else
                  6+4*(s-4)
            else
              if s<9 then
                if s<7 then
                  15
                else
                  21+7*(s-7)
              else
                if s<11 then
                  36+9*(s-9)
                else
                  55+11*(s-11)
          else
            if s<19 then
              if s<16 then
                if s<14 then
                  78
                else
                  91+14*(s-14)
              else
                if s<17 then
                  120
                else
                  136+17*(s-17)
            else
              if s<22 then
                if s<20 then
                  171
                else
                  190+20*(s-20)
              else
                if s<24 then
                  231+22*(s-22)
                else
                  276+24*(s-24)
        else
          if s<39 then
            if s<32 then
              if s<29 then
                if s<27 then
                  325
                else
                  351+27*(s-27)
              else
                if s<30 then
                  406
                else
                  435+30*(s-30)
            else
              if s<35 then
                if s<33 then
                  496
                else
                  528+33*(s-33)
              else
                if s<37 then
                  595+35*(s-35)
                else
                  666+37*(s-37)
          else
            if s<46 then
              if s<42 then
                if s<40 then
                  741
                else
                  780+40*(s-40)
              else
                if s<44 then
                  861+42*(s-42)
                else
                  946+44*(s-44)
            else
              if s<49 then
                if s<47 then
                  1035
                else
                  1081+47*(s-47)
              else
                if s<51 then
                  1176+49*(s-49)
                else
                  1275+51*(s-51)
      else
        if s<80 then
          if s<66 then
            if s<59 then
              if s<56 then
                if s<54 then
                  1378
                else
                  1431+54*(s-54)
              else
                if s<57 then
                  1540
                else
                  1596+57*(s-57)
            else
              if s<62 then
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
              else
                if s<64 then
                  1891+62*(s-62)
                else
                  2016+64*(s-64)
          else
            if s<73 then
              if s<69 then
                if s<67 then
                  2145
                else
                  2211+67*(s-67)
              else
                if s<71 then
                  2346+69*(s-69)
                else
                  2485+71*(s-71)
            else
              if s<76 then
                if s<74 then
                  2628
                else
                  2701+74*(s-74)
              else
                if s<78 then
                  2850+76*(s-76)
                else
                  3003+78*(s-78)
        else
          if s<93 then
            if s<86 then
              if s<83 then
                if s<81 then
                  3160
                else
                  3240+81*(s-81)
              else
                if s<84 then
                  3403
                else
                  3486+84*(s-84)
            else
              if s<89 then
                if s<87 then
                  3655
                else
                  3741+87*(s-87)
              else
                if s<91 then
                  3916+89*(s-89)
                else
                  4095+91*(s-91)
          else
            if s<100 then
              if s<96 then
                if s<94 then
                  4278
                else
                  4371+94*(s-94)
              else
                if s<98 then
                  4560+96*(s-96)
                else
                  4753+98*(s-98)
            else
              if s<103 then
                if s<101 then
                  4950
                else
                  5050+101*(s-101)
              else
                if s<105 then
                  5253+103*(s-103)
                else
                  5460+105*(s-105)
    else
      if s<161 then
        if s<134 then
          if s<120 then
            if s<113 then
              if s<110 then
                if s<108 then
                  5671
                else
                  5672+2*(s-108)
              else
                if s<111 then
                  5677
                else
                  5681+5*(s-111)
            else
              if s<116 then
                if s<114 then
                  5692
                else
                  5699+8*(s-114)
              else
                if s<118 then
                  5716+10*(s-116)
                else
                  5737+12*(s-118)
          else
            if s<127 then
              if s<123 then
                if s<121 then
                  5762
                else
                  5776+15*(s-121)
              else
                if s<125 then
                  5807+17*(s-123)
                else
                  5842+19*(s-125)
            else
              if s<130 then
                if s<128 then
                  5881
                else
                  5902+22*(s-128)
              else
                if s<132 then
                  5947+24*(s-130)
                else
                  5996+26*(s-132)
        else
          if s<147 then
            if s<140 then
              if s<137 then
                if s<135 then
                  6049
                else
                  6077+29*(s-135)
              else
                if s<138 then
                  6136
                else
                  6167+32*(s-138)
            else
              if s<143 then
                if s<141 then
                  6232
                else
                  6266+35*(s-141)
              else
                if s<145 then
                  6337+37*(s-143)
                else
                  6412+39*(s-145)
          else
            if s<154 then
              if s<150 then
                if s<148 then
                  6491
                else
                  6532+42*(s-148)
              else
                if s<152 then
                  6617+44*(s-150)
                else
                  6706+46*(s-152)
            else
              if s<157 then
                if s<155 then
                  6799
                else
                  6847+49*(s-155)
              else
                if s<159 then
                  6946+51*(s-157)
                else
                  7049+53*(s-159)
      else
        if s<188 then
          if s<174 then
            if s<167 then
              if s<164 then
                if s<162 then
                  7156
                else
                  7211+56*(s-162)
              else
                if s<165 then
                  7324
                else
                  7382+59*(s-165)
            else
              if s<170 then
                if s<168 then
                  7501
                else
                  7562+62*(s-168)
              else
                if s<172 then
                  7687+64*(s-170)
                else
                  7816+66*(s-172)
          else
            if s<181 then
              if s<177 then
                if s<175 then
                  7949
                else
                  8017+69*(s-175)
              else
                if s<179 then
                  8156+71*(s-177)
                else
                  8299+73*(s-179)
            else
              if s<184 then
                if s<182 then
                  8446
                else
                  8521+76*(s-182)
              else
                if s<186 then
                  8674+78*(s-184)
                else
                  8831+80*(s-186)
        else
          if s<201 then
            if s<194 then
              if s<191 then
                if s<189 then
                  8992
                else
                  9074+83*(s-189)
              else
                if s<192 then
                  9241
                else
                  9326+86*(s-192)
            else
              if s<197 then
                if s<195 then
                  9499
                else
                  9587+89*(s-195)
              else
                if s<199 then
                  9766+91*(s-197)
                else
                  9949+93*(s-199)
          else
            if s<208 then
              if s<204 then
                if s<202 then
                  10136
                else
                  10231+96*(s-202)
              else
                if s<206 then
                  10424+98*(s-204)
                else
                  10621+100*(s-206)
            else
              if s<211 then
                if s<209 then
                  10822
                else
                  10924+103*(s-209)
              else
                if s<213 then
                  11131+105*(s-211)
                else
                  11342+107*(s-213)
  else
    if s<322 then
      if s<268 then
        if s<241 then
          if s<228 then
            if s<221 then
              if s<218 then
                if s<216 then
                  11693
                else
                  11752+60*(s-216)
              else
                11872+60*(s-218)
            else
              if s<224 then
                12053+61*(s-221)
              else
                12236+62*(s-224)
          else
            if s<234 then
              if s<231 then
                12484+63*(s-228)
              else
                if s<232 then
                  12673
                else
                  12736+64*(s-232)
            else
              if s<237 then
                12864+64*(s-234)
              else
                13057+65*(s-237)
        else
          if s<254 then
            if s<247 then
              if s<244 then
                13318+66*(s-241)
              else
                13516+67*(s-244)
            else
              if s<250 then
                if s<248 then
                  13717
                else
                  13784+68*(s-248)
              else
                if s<252 then
                  13920+68*(s-250)
                else
                  14056+69*(s-252)
          else
            if s<261 then
              if s<257 then
                14194+69*(s-254)
              else
                14402+70*(s-257)
            else
              if s<264 then
                14683+71*(s-261)
              else
                14896+72*(s-264)
      else
        if s<295 then
          if s<281 then
            if s<274 then
              if s<271 then
                15184+73*(s-268)
              else
                if s<272 then
                  15403
                else
                  15476+74*(s-272)
            else
              if s<277 then
                15624+74*(s-274)
              else
                15847+75*(s-277)
          else
            if s<288 then
              if s<284 then
                16148+76*(s-281)
              else
                16376+77*(s-284)
            else
              if s<291 then
                16684+78*(s-288)
              else
                if s<293 then
                  16918+78*(s-291)
                else
                  17075+79*(s-293)
        else
          if s<308 then
            if s<301 then
              if s<298 then
                if s<296 then
                  17233
                else
                  17312+80*(s-296)
              else
                17472+80*(s-298)
            else
              if s<304 then
                17713+81*(s-301)
              else
                17956+82*(s-304)
          else
            if s<315 then
              if s<311 then
                18284+83*(s-308)
              else
                if s<313 then
                  18533+83*(s-311)
                else
                  18700+84*(s-313)
            else
              if s<318 then
                if s<316 then
                  18868
                else
                  18952+85*(s-316)
              else
                if s<320 then
                  19122+85*(s-318)
                else
                  19292+86*(s-320)
    else
      if s<376 then
        if s<349 then
          if s<335 then
            if s<328 then
              if s<325 then
                19464+86*(s-322)
              else
                19723+87*(s-325)
            else
              if s<331 then
                19984+88*(s-328)
              else
                if s<333 then
                  20248+88*(s-331)
                else
                  20425+89*(s-333)
          else
            if s<342 then
              if s<338 then
                if s<336 then
                  20603
                else
                  20692+90*(s-336)
              else
                if s<340 then
                  20872+90*(s-338)
                else
                  21052+91*(s-340)
            else
              if s<345 then
                21234+91*(s-342)
              else
                21508+92*(s-345)
        else
          if s<362 then
            if s<355 then
              if s<352 then
                21877+93*(s-349)
              else
                22156+94*(s-352)
            else
              if s<358 then
                if s<356 then
                  22438
                else
                  22532+95*(s-356)
              else
                if s<360 then
                  22722+95*(s-358)
                else
                  22912+96*(s-360)
          else
            if s<369 then
              if s<365 then
                23104+96*(s-362)
              else
                23393+97*(s-365)
            else
              if s<372 then
                23782+98*(s-369)
              else
                24076+99*(s-372)
      else
        if s<403 then
          if s<389 then
            if s<382 then
              if s<379 then
                24472+100*(s-376)
              else
                if s<380 then
                  24772
                else
                  24872+101*(s-380)
            else
              if s<385 then
                25074+101*(s-382)
              else
                25378+102*(s-385)
          else
            if s<396 then
              if s<392 then
                25787+103*(s-389)
              else
                26096+104*(s-392)
            else
              if s<399 then
                26512+105*(s-396)
              else
                if s<401 then
                  26827+105*(s-399)
                else
                  27038+106*(s-401)
        else
          if s<416 then
            if s<409 then
              if s<406 then
                if s<404 then
                  27250
                else
                  27356+107*(s-404)
              else
                27570+107*(s-406)
            else
              if s<412 then
                27892+108*(s-409)
              else
                28216+109*(s-412)
          else
            if s<423 then
              if s<419 then
                28652+110*(s-416)
              else
                if s<421 then
                  28982+110*(s-419)
                else
                  29203+111*(s-421)
            else
              if s<426 then
                if s<424 then
                  29425
                else
                  29536+112*(s-424)
              else
                if s<428 then
                  29760+112*(s-426)
                else
                  29984+113*(s-428)

private theorem slice_0 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 430 32 (row 54 values) 13=true := by decide +kernel

private theorem rows : (List.range (order 54+1)).all (row 54 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<14 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13

theorem profile : Nonempty (Profile 54) :=
  profile_from_rows 54 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData54
