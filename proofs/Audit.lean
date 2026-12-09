import Locus
import Lean

open Lean in
def Audit.declaration? (env : Environment) (name : Name) : Option ConstantInfo := do
  let idx ← env.getModuleIdxFor? name
  guard ((`Locus).isPrefixOf env.header.moduleNames[idx]!)
  env.find? name

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `Locus.Audience.foreign_visit, `Locus.Audience.projected_history,
    `Locus.Audience.personal_scan, `Locus.Audience.scan_stays_clear, `Locus.Audience.word_exact,
    `Locus.Audience.word_bits, `Locus.Audience.word_recipient,
    `Locus.Audience.head_lookup, `Locus.Audience.head_after_bit, `Locus.Audience.historical_bit,
    `Locus.Gap.observed, `Locus.Gap.single_address, `Locus.Gap.cached_payload, `Locus.Gap.maximal, `Locus.Gap.boundary,
    `Locus.Gap.word_budget, `Locus.Gap.exhausted, `Locus.Gap.replay, `Locus.Gap.single_visit,
    `Locus.Crossing.entity_visit, `Locus.Crossing.can_erase, `Locus.Crossing.absent_iff_silent,
    `Locus.Crossing.continuation_exact, `Locus.Crossing.same_entity,
    `Locus.Crossing.word_bit, `Locus.Crossing.masks_exact, `Locus.Crossing.scan_word,
    `Locus.Crossing.lower_bound,
    `Locus.Endpoints.read_exact, `Locus.Endpoints.uniform_reuse,
    `Locus.Region.root_trace, `Locus.Region.unit_erasure, `Locus.Region.root_needed, `Locus.Region.own_move,
    `Locus.Region.projected_move, `Locus.Region.quiet_tag, `Locus.Region.recipient,
    `Locus.numeric_exact, `Locus.int64_distance_exact,
    `Locus.ClosedShape.canonical_intersects, `Locus.ClosedShape.canonical_iff_region,
    `Locus.ClosedShape.fields_iff_legal_points,
    `Locus.tree_cover_complete, `Locus.query_exact, `Locus.query_unique,
    `Locus.ClosedShape.query_branch_complete, `Locus.ClosedShape.query_visit_rows,
    `Locus.ClosedShape.query_point_witness, `Locus.ClosedShape.query_visits_le_bounds,
    `Locus.join_incremental, `Locus.membership_reconstructs,
    `Locus.machine_invariant, `Locus.snapshot_coherent,
    `Locus.joint_publish, `Locus.joint_reclaim, `Locus.watch_cut,
    `Locus.history_advance, `Locus.history_close, `Locus.history_cancel,
    `Locus.publication_refines, `Locus.history_linearizable, `Locus.real_time_order,
    `Locus.change_prefix_complete, `Locus.Prefix.complete_prefix,
    `Locus.Prefix.Step.history_eq, `Locus.Prefix.Step.output_eq,
    `Locus.Prefix.Step.frontier, `Locus.Prefix.at_end,
    `Locus.terminal_exact, `Locus.cancellation_prefix,
    `Locus.Closing.ticket_word, `Locus.Closing.initial, `Locus.Closing.preserves,
    `Locus.Closing.run_valid, `Locus.Closing.late_help, `Locus.Closing.protected_head,
    `Locus.Closing.protect, `Locus.Closing.close_available, `Locus.Closing.retained_interval,
    `Locus.storage_bounded, `Locus.closure_version_reserve,
    `Locus.lease_generation_increases, `Locus.admission_slack,
    `Locus.mutation_lock_free, `Locus.traversal_decreases,
    `Locus.word_version_exact, `Locus.word_slot_exact,
    `Locus.word_uint64_exact, `Locus.root_word_injective,
    `Locus.commit_safe, `Locus.reuse_safe, `Locus.resident_count_bounded,
    `Locus.scan_transport, `Locus.scan_complete, `Locus.late_announcement_safe,
    `Locus.history_scan_from_raw, `Locus.frozen_scan_sound, `Locus.scanSkips_one_sample, `Locus.stable_lease_samples,
    `Locus.lease_run_safe, `Locus.stale_release_isolated, `Locus.watch_step_projects,
    `Locus.watch_record_extension, `Locus.window_step_shared,
    `Locus.initial_machine_safe, `Locus.machine_step_safe, `Locus.go_refines_machine,
    `Locus.source_trace_refines, `Locus.machine_scans_survive, `Locus.retained_payload_stable,
    `Locus.sealed_trace_quiet, `Locus.no_orphan_reservation, `Locus.private_count_bounded,
    `Locus.finalization_helpable, `Locus.admission_progress, `Locus.close_settles,
    `Locus.source_mutation_progress, `Locus.live_permutation_update, `Locus.vacancy_bound,
    `Locus.path_code_injective, `Locus.stackless_successor, `Locus.word_successor, `Locus.heap_word_skip,
    `Locus.heap_height_le, `Locus.prefix_root_address, `Locus.heap_prefix_tree, `Locus.subtree_word_successor,
    `Locus.indexed_tree_capacity_independent, `Locus.spatial_visits_capacity_independent, `Locus.indexed_live_visit_bound,
    `Locus.heap_skip_refines,
    `Locus.heap_descend_refines, `Locus.heap_leaf_interval, `Locus.heap_node_bound,
    `Locus.array_enumeration, `Locus.streamed_query_exact,
    `Locus.transitions_unique, `Locus.partial_delivery_exact,
    `Locus.streamed_membership_reconstructs, `Locus.spatial_delta_complete,
    `Locus.spatial_group_reconstructs, `Locus.spatial_core_refines,
    `Locus.source_control_progress, `Locus.executable_refines,
    `Locus.source_prefix_reconstructs, `Locus.entity_census_preserved,
    `Locus.window_step_run,
    `Locus.publishing_writer, `Locus.executable_publication_returns,
    `Locus.indexed_apply_valid, `Locus.indexed_fold_valid,
    `Locus.indexed_history_delivery, `Locus.indexed_source_reconstructs,
    `Locus.lifecycle_step_refines, `Locus.lifecycle_scans_survive,
    `Locus.activation_cut_exact, `Locus.subscription_cut_exact, `Locus.seal_cut_exact,
    `Locus.lifecycle_sealed_quiet, `Locus.lifecycle_trace_refines,
    `Locus.executable_trace_refines, `Locus.executable_membership,
    `Locus.executable_fixed_head_bound, `Locus.executable_control_progress,
    `Locus.decoder_window_exact, `Locus.decoder_complete_advances, `Locus.decoder_reactivation,
    `Locus.decoder_step_projects, `Locus.executable_past, `Locus.activation_token_payload,
    `Locus.box_clip_exact, `Locus.box_clip_legal_witness, `Locus.clipped_walk_descend,
    `Locus.box_overlap_hits, `Locus.ball_box_hits, `Locus.box_clip_hits, `Locus.clipped_walk_skip,
    `Locus.lifecycle_activation, `Locus.lifecycle_closure, `Locus.initial_closed_windows,
    `Locus.activation_initial_membership, `Locus.executable_region_open,
    `Locus.executable_activation, `Locus.executable_sealed_absent, `Locus.executable_trace_closed_windows,
    `Locus.executable_request_interval, `Locus.executable_live_cut, `Locus.executable_invocation, `Locus.executable_admitted, `Locus.initial_reserved,
    `Locus.executable_activation_reserve, `Locus.executable_refusal_reserve,
    `Locus.executable_reserves, `Locus.executable_reserve_unique, `Locus.executable_generations,
    `Locus.executable_retired_absent, `Locus.executable_removal_retires,
    `Locus.executable_commit, `Locus.commit_access, `Locus.initial_backing,
    `Locus.writer_preserves_backing, `Locus.executable_backing, `Locus.ordinary_candidate_live,
    `Locus.executable_return_clear, `Locus.executable_frontier_origin, `Locus.executable_advance_empty,
    `Locus.executable_read_version, `Locus.executable_receipt_run, `Locus.executable_complete_rows,
    `Locus.archived_rows, `Locus.executable_received, `Locus.executable_prefix_membership,
    `Locus.executable_initial_membership, `Locus.abort_candidate_clear,
    `Locus.initial_walk_issues, `Locus.region_walk_issues, `Locus.executable_rollback, `Locus.sealed_root_payload,
    `Locus.array_seal_address, `Locus.array_ordinary_address, `Locus.executable_address, `Locus.executable_seal_available,
    `Locus.executable_return_cause, `Locus.executable_matching_cas, `Locus.executable_stable_spare,
    `Locus.insert_enabled, `Locus.executable_insert_return, `Locus.heap_visit_limit,
    `Locus.executable_idle_seal, `Locus.executable_call_base, `Locus.executable_fresh_scan, `Locus.executable_quiet_insert,
    `Locus.executable_read_limits, `Locus.executable_issued_work, `Locus.executable_work_conserved,
    `Locus.executable_version_work, `Locus.ReadCall.run, `Locus.executable_call_budget,
    `Locus.executable_local_stage, `Locus.executable_insert_cas,
    `Locus.array_watch_count, `Locus.executable_selection, `Locus.executable_watch_capacity,
    `Locus.executable_sealed_writer, `Locus.executable_repeat_close, `Locus.executable_call_window,
    `Locus.executable_call_result, `Locus.executable_call_release, `Locus.executable_terminal_release,
    `Locus.executable_terminal_frontier, `Locus.ReadLoop.at_cut,
    `Locus.ball_encloses_exact, `Locus.box_encloses_exact, `Locus.nearest_axis_gap, `Locus.extent_encloses_ball,
    `Locus.enclosure_axis_bound, `Locus.enclosure_int64, `Locus.region_at_ball, `Locus.coverage_exact,
    `Locus.coverage_at_scale, `Locus.region_box_hits, `Locus.ball_ball_hits, `Locus.uniform_region_hits,
    `Locus.tangencies_same_range, `Locus.coverage_branch_overlap, `Locus.tree_visits_mono,
    `Locus.overlapsBox_exact, `Locus.sameClip_exact, `Locus.tree_visits_bounded,
    `Locus.branch_first_visit, `Locus.tree_visit_rows, `Locus.indexed_tree_entries, `Locus.indexed_visits_bounded,
    `Locus.ClosedShape.intersects_exact, `Locus.ClosedShape.population_box_hits,
    `Locus.spatial_visit_rows, `Locus.spatial_publication_visits,
    `Locus.ClosedShape.canonical_isBox, `Locus.ClosedShape.region_visits_fields,
    `Locus.ClosedShape.activation_visits_fields,
    `Locus.ClosedShape.thin_exact, `Locus.ClosedShape.thin_cover_admitted,
    `Locus.Disk.representable_iff,
    `Locus.Disk.level_greatest, `Locus.Disk.threshold,
    `Locus.Disk.word_level,
    `Locus.Plane.disk_points, `Locus.Plane.reach_int64, `Locus.ClosedShape.native_plane_moves,
    `Locus.ClosedShape.plane_contacts, `Locus.ClosedShape.different_plane_sections, `Locus.plane_root_visit, `Locus.Plane.slab_points,
    `Locus.ClosedShape.slab_contacts, `Locus.slab_root_visit,
    `Locus.same_rows_exact, `Locus.ClosedShape.row_pruning, `Locus.segment_axis_complete, `Locus.line_slice_equal, `Locus.ClosedShape.segment_pruning,
    `Locus.Frames.head_decodes, `Locus.Frames.payload_interval, `Locus.Frames.later_address,
    `Locus.Frames.retained_bound, `Locus.Frames.publish, `Locus.Frames.close,
    `Locus.Frames.silent_iff_absent, `Locus.Frames.pinned_payload,
    `Locus.spatial_visit_cost, `Locus.executable_issued_visits, `Locus.executable_read_prefix, `Locus.executable_advance_cost,
    `Locus.executable_caught_up_cost, `Locus.executable_repeat_close_clear,
    `Locus.Source.Step.project, `Locus.Source.Run.project, `Locus.Source.Run.holds,
    `Locus.Source.snapshot_payload, `Locus.Source.read_head_frame, `Locus.Source.read_older_mark,
    `Locus.Source.publication_busy, `Locus.Source.invoke_requires_free,
    `Locus.Source.lane_released, `Locus.Source.response_ready, `Locus.Source.Run.reply_origin, `Locus.Source.response_origin,
    `Locus.Source.finish_decided, `Locus.Source.busy_unsettled, `Locus.Source.repeat_close_decision,
    `Locus.Source.closed_reserve_returned, `Locus.Source.cached_close_result,
    `Locus.Source.ReadPath.project, `Locus.Source.Read.run, `Locus.Source.Read.call, `Locus.Source.Read.caught_up_cost,
    `Locus.Source.ReadPath.drain_ready, `Locus.Source.Read.more_can_read,
    `Locus.morton2_exact, `Locus.morton3_exact,
    `Locus.morton_slot_order, `Locus.morton_slot_unique, `Locus.sorted_rank_cut, `Locus.present_rank,
    `Locus.erased_rank_cut, `Locus.moved_order_sorted,
    `Locus.moved_order, `Locus.removed_order, `Locus.move_rank_map, `Locus.move_rank_outside,
    `Locus.refit_parent_level, `Locus.refit_band_exact, `Locus.refit_parent_band, `Locus.refit_heap_exact, `Locus.moved_heap_cover,
    `Locus.moved_heap_visits, `Locus.refit_write_bound, `Locus.single_rank_writes]
  for name in required do
    unless (Audit.declaration? env name).any (·.isTheorem) do
      throwError "Missing required theorem in a Locus module: {name}"
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some info := Audit.declaration? env name then
      if let .axiomInfo _ := info then
        throwError "Local axiom: {name}"
      if info.isTheorem then
        let axioms ← collectAxioms name
        for axiomName in axioms do
          unless allowed.contains axiomName do
            throwError "Unapproved axiom {axiomName} in {name}"
        logInfo m!"{name}: {axioms}"
        checked := checked + 1
  if checked == 0 then
    throwError "No spatial theorems checked"
  logInfo m!"Checked {checked} spatial theorems"
