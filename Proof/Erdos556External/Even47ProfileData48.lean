module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 48. -/
namespace Erdos556External.Even47ProfileData48

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<191 then
    if s<95 then
      if s<47 then
        if s<23 then
          if s<11 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<8 then
                if s<6 then
                  10
                else
                  15+6*(s-6)
              else
                if s<9 then
                  28
                else
                  36+9*(s-9)
          else
            if s<17 then
              if s<14 then
                if s<12 then
                  55
                else
                  66+12*(s-12)
              else
                if s<15 then
                  91
                else
                  105+15*(s-15)
            else
              if s<20 then
                if s<18 then
                  136
                else
                  153+18*(s-18)
              else
                if s<21 then
                  190
                else
                  210+21*(s-21)
        else
          if s<35 then
            if s<29 then
              if s<26 then
                if s<24 then
                  253
                else
                  276+24*(s-24)
              else
                if s<27 then
                  325
                else
                  351+27*(s-27)
            else
              if s<32 then
                if s<30 then
                  406
                else
                  435+30*(s-30)
              else
                if s<33 then
                  496
                else
                  528+33*(s-33)
          else
            if s<41 then
              if s<38 then
                if s<36 then
                  595
                else
                  630+36*(s-36)
              else
                if s<39 then
                  703
                else
                  741+39*(s-39)
            else
              if s<44 then
                if s<42 then
                  820
                else
                  861+42*(s-42)
              else
                if s<45 then
                  946
                else
                  990+45*(s-45)
      else
        if s<71 then
          if s<59 then
            if s<53 then
              if s<50 then
                if s<48 then
                  1081
                else
                  1128+48*(s-48)
              else
                if s<51 then
                  1225
                else
                  1275+51*(s-51)
            else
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
            if s<65 then
              if s<62 then
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
              else
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
            else
              if s<68 then
                if s<66 then
                  2080
                else
                  2145+66*(s-66)
              else
                if s<69 then
                  2278
                else
                  2346+69*(s-69)
        else
          if s<83 then
            if s<77 then
              if s<74 then
                if s<72 then
                  2485
                else
                  2556+72*(s-72)
              else
                if s<75 then
                  2701
                else
                  2775+75*(s-75)
            else
              if s<80 then
                if s<78 then
                  2926
                else
                  3003+78*(s-78)
              else
                if s<81 then
                  3160
                else
                  3240+81*(s-81)
          else
            if s<89 then
              if s<86 then
                if s<84 then
                  3403
                else
                  3486+84*(s-84)
              else
                if s<87 then
                  3655
                else
                  3741+87*(s-87)
            else
              if s<92 then
                if s<90 then
                  3916
                else
                  4005+90*(s-90)
              else
                if s<93 then
                  4186
                else
                  4278+93*(s-93)
    else
      if s<143 then
        if s<119 then
          if s<107 then
            if s<101 then
              if s<98 then
                if s<96 then
                  4465
                else
                  4466+2*(s-96)
              else
                if s<99 then
                  4471
                else
                  4475+5*(s-99)
            else
              if s<104 then
                if s<102 then
                  4486
                else
                  4493+8*(s-102)
              else
                if s<105 then
                  4510
                else
                  4520+11*(s-105)
          else
            if s<113 then
              if s<110 then
                if s<108 then
                  4543
                else
                  4556+14*(s-108)
              else
                if s<111 then
                  4585
                else
                  4601+17*(s-111)
            else
              if s<116 then
                if s<114 then
                  4636
                else
                  4655+20*(s-114)
              else
                if s<117 then
                  4696
                else
                  4718+23*(s-117)
        else
          if s<131 then
            if s<125 then
              if s<122 then
                if s<120 then
                  4765
                else
                  4790+26*(s-120)
              else
                if s<123 then
                  4843
                else
                  4871+29*(s-123)
            else
              if s<128 then
                if s<126 then
                  4930
                else
                  4961+32*(s-126)
              else
                if s<129 then
                  5026
                else
                  5060+35*(s-129)
          else
            if s<137 then
              if s<134 then
                if s<132 then
                  5131
                else
                  5168+38*(s-132)
              else
                if s<135 then
                  5245
                else
                  5285+41*(s-135)
            else
              if s<140 then
                if s<138 then
                  5368
                else
                  5411+44*(s-138)
              else
                if s<141 then
                  5500
                else
                  5546+47*(s-141)
      else
        if s<167 then
          if s<155 then
            if s<149 then
              if s<146 then
                if s<144 then
                  5641
                else
                  5690+50*(s-144)
              else
                if s<147 then
                  5791
                else
                  5843+53*(s-147)
            else
              if s<152 then
                if s<150 then
                  5950
                else
                  6005+56*(s-150)
              else
                if s<153 then
                  6118
                else
                  6176+59*(s-153)
          else
            if s<161 then
              if s<158 then
                if s<156 then
                  6295
                else
                  6356+62*(s-156)
              else
                if s<159 then
                  6481
                else
                  6545+65*(s-159)
            else
              if s<164 then
                if s<162 then
                  6676
                else
                  6743+68*(s-162)
              else
                if s<165 then
                  6880
                else
                  6950+71*(s-165)
        else
          if s<179 then
            if s<173 then
              if s<170 then
                if s<168 then
                  7093
                else
                  7166+74*(s-168)
              else
                if s<171 then
                  7315
                else
                  7391+77*(s-171)
            else
              if s<176 then
                if s<174 then
                  7546
                else
                  7625+80*(s-174)
              else
                if s<177 then
                  7786
                else
                  7868+83*(s-177)
          else
            if s<185 then
              if s<182 then
                if s<180 then
                  8035
                else
                  8120+86*(s-180)
              else
                if s<183 then
                  8293
                else
                  8381+89*(s-183)
            else
              if s<188 then
                if s<186 then
                  8560
                else
                  8651+92*(s-186)
              else
                if s<189 then
                  8836
                else
                  8930+95*(s-189)
  else
    if s<286 then
      if s<238 then
        if s<214 then
          if s<202 then
            if s<196 then
              if s<193 then
                9281+53*(s-191)
              else
                9388+54*(s-193)
            else
              if s<199 then
                9550+55*(s-196)
              else
                if s<200 then
                  9715
                else
                  9770+56*(s-200)
          else
            if s<208 then
              if s<205 then
                9882+56*(s-202)
              else
                10051+57*(s-205)
            else
              if s<211 then
                10222+58*(s-208)
              else
                if s<212 then
                  10396
                else
                  10454+59*(s-212)
        else
          if s<226 then
            if s<220 then
              if s<217 then
                10572+59*(s-214)
              else
                10750+60*(s-217)
            else
              if s<223 then
                10930+61*(s-220)
              else
                if s<224 then
                  11113
                else
                  11174+62*(s-224)
          else
            if s<232 then
              if s<229 then
                11298+62*(s-226)
              else
                11485+63*(s-229)
            else
              if s<235 then
                11674+64*(s-232)
              else
                if s<236 then
                  11866
                else
                  11930+65*(s-236)
      else
        if s<262 then
          if s<250 then
            if s<244 then
              if s<241 then
                12060+65*(s-238)
              else
                12256+66*(s-241)
            else
              if s<247 then
                12454+67*(s-244)
              else
                if s<248 then
                  12655
                else
                  12722+68*(s-248)
          else
            if s<256 then
              if s<253 then
                12858+68*(s-250)
              else
                13063+69*(s-253)
            else
              if s<259 then
                if s<257 then
                  13286
                else
                  13376+91*(s-257)
              else
                if s<260 then
                  13559
                else
                  13652+94*(s-260)
        else
          if s<274 then
            if s<268 then
              if s<265 then
                13817+71*(s-262)
              else
                14031+72*(s-265)
            else
              if s<271 then
                14247+73*(s-268)
              else
                if s<272 then
                  14466
                else
                  14539+74*(s-272)
          else
            if s<280 then
              if s<277 then
                14687+74*(s-274)
              else
                14910+75*(s-277)
            else
              if s<283 then
                15135+76*(s-280)
              else
                if s<284 then
                  15363
                else
                  15439+77*(s-284)
    else
      if s<334 then
        if s<310 then
          if s<298 then
            if s<292 then
              if s<289 then
                15593+77*(s-286)
              else
                15825+78*(s-289)
            else
              if s<295 then
                16059+79*(s-292)
              else
                if s<296 then
                  16296
                else
                  16375+80*(s-296)
          else
            if s<304 then
              if s<301 then
                16535+80*(s-298)
              else
                16776+81*(s-301)
            else
              if s<307 then
                17019+82*(s-304)
              else
                if s<308 then
                  17265
                else
                  17347+83*(s-308)
        else
          if s<322 then
            if s<316 then
              if s<313 then
                17513+83*(s-310)
              else
                17763+84*(s-313)
            else
              if s<319 then
                18015+85*(s-316)
              else
                if s<320 then
                  18270
                else
                  18355+86*(s-320)
          else
            if s<328 then
              if s<325 then
                18527+86*(s-322)
              else
                18786+87*(s-325)
            else
              if s<331 then
                19047+88*(s-328)
              else
                if s<332 then
                  19311
                else
                  19399+89*(s-332)
      else
        if s<358 then
          if s<346 then
            if s<340 then
              if s<337 then
                19577+89*(s-334)
              else
                19845+90*(s-337)
            else
              if s<343 then
                20115+91*(s-340)
              else
                if s<344 then
                  20388
                else
                  20479+92*(s-344)
          else
            if s<352 then
              if s<349 then
                20663+92*(s-346)
              else
                20940+93*(s-349)
            else
              if s<355 then
                21219+94*(s-352)
              else
                if s<356 then
                  21501
                else
                  21595+95*(s-356)
        else
          if s<370 then
            if s<364 then
              if s<361 then
                21785+95*(s-358)
              else
                22071+96*(s-361)
            else
              if s<367 then
                22359+97*(s-364)
              else
                if s<368 then
                  22650
                else
                  22747+98*(s-368)
          else
            if s<376 then
              if s<373 then
                22943+98*(s-370)
              else
                23238+99*(s-373)
            else
              if s<379 then
                23535+100*(s-376)
              else
                if s<380 then
                  23835
                else
                  23935+101*(s-380)

private theorem slice_0 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 382 32 (row 48 values) 11=true := by decide +kernel

private theorem rows : (List.range (order 48+1)).all (row 48 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<12 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 48) :=
  profile_from_rows 48 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData48
