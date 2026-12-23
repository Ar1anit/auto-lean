/** How much of a task is done, in percent. */
export function progress(done: number, total: number): number {
  if (total === 0) return 100;
  return Math.round((100 * done) / total);
}
